// =============================================================================
// SWEN90010 Assignment 2 — Redis/ChatGPT Data Leakage Model
// =============================================================================
//
// Student 1: [BO HUANG, 1584795]
// Student 2: [Name, Student ID]
// Student 2: [Name, Student ID]
//
// =============================================================================

// Debugging: each action predicate records which action was last performed,
// to make it easier to interpret traces produced by Alloy.
// The correspondence between Action values and predicates is:
//   DoNothing           -> do_nothing
//   UserSendReq         -> action_user_send_http_request
//   UserRecvResp        -> action_user_recv_http_response
//   RecvReqAcquireConn  -> action_recv_http_request_and_acquire_connection
//   RedisProcess        -> action_redis_process_connection
//   ReleaseConnSendResp -> action_release_connection_and_send_http_response
//   RequestCancelled    -> action_user_request_cancelled
abstract sig Action {}
one sig DoNothing, UserSendReq, UserRecvResp, RecvReqAcquireConn,
              RedisProcess, ReleaseConnSendResp, RequestCancelled extends Action {}

// Data is the abstract type of all data in the system.
// UserData represents data that belongs to a specific user.
// DataRequestCancelled is a special sentinel value used to inform
// a user that their request was cancelled.
abstract sig Data {}
sig UserData extends Data {}
one sig DataRequestCancelled extends Data {}

// Each User has a set of UserData items that belong to them.
sig User {
  my_data : set UserData
}

// Task 1a: Write a predicate user_data_disjoint that expresses the property
// that no two different users share any data items. Test it, then promote
// it to a fact.

fact user_data_disjoint {
  // For any two distinct users, their my_data sets must not intersect.
  // "u1.my_data & u2.my_data" is the intersection of their data sets.
  // "no X" asserts that set X is empty.
  all u1, u2 : User | u1 != u2 implies no (u1.my_data & u2.my_data)
}

// HTTP messages carry Data as their contents.
// An HTTPRequest is sent by a user (src) to the server.
// An HTTPResponse is sent by the server to a user (dest).
abstract sig HTTPMessage {
  contents : Data
}

sig HTTPResponse extends HTTPMessage {
  dest : User
}

sig HTTPRequest extends HTTPMessage {
  src : User
}

// Connections model the Redis connection pool. Each connection can be
// allocated to at most one user at a time and has separate send/recv
// data buffers for communicating with the Redis backend.
sig Connection {}

// The State records the current state of the entire system.
// http_network: holds at most one HTTP message in transit between users and the server.
// connection_send_data: for each connection, the user data being sent to Redis.
// connection_recv_data: for each connection, the user data received back from Redis.
// connection_for: records which user (if any) each connection is currently allocated to.
// last_action: records the most recent action, for debugging/trace readability.
one sig State {
  var http_network : lone HTTPMessage,
  var connection_send_data : Connection -> lone UserData,
  var connection_recv_data : Connection -> lone UserData,
  var connection_for : Connection -> lone User,
  var last_action : Action
}

// When BugFixed is present, the bug fix is enabled.
// When BugFixed is absent, the system exhibits the vulnerable behaviour.
lone sig BugFixed {}

// Task 1b: Complete the Init predicate.
pred Init {
  // The HTTP network carries no message.
  no State.http_network
  
  // No connection has data in its send buffer.
  no State.connection_send_data
  
  // No connection has data in its receive buffer.
  no State.connection_recv_data
  
  // No connection is allocated to any user.
  no State.connection_for
  
  // The "previous action" is the no-op marker, since nothing has happened yet.
  State.last_action = DoNothing
}

// Task 1c: Complete the action_user_send_http_request predicate.
pred action_user_send_http_request {
  // -------- Preconditions --------
  // The network must be empty before a user can send a new request,
  // because http_network can hold at most one message at a time.
  no State.http_network
  
  // -------- Effect: pick a sender, a piece of their data, and a request --------
  // There exists some user u, some data d owned by u, and some HTTPRequest req
  // such that, after this action, the network carries req with src=u, contents=d.
  some u : User, d : UserData, req : HTTPRequest | {
    // The chosen data must belong to the sending user.
    d in u.my_data
    
    // The request on the wire is tagged as coming from u and carries d.
    req.src = u
    req.contents = d
    
    // In the next state, the network holds this specific request.
    State.http_network' = req
  }
  
  // -------- Frame conditions: other state fields unchanged --------
  State.connection_send_data' = State.connection_send_data
  State.connection_recv_data' = State.connection_recv_data
  State.connection_for'       = State.connection_for
  
  // -------- Bookkeeping --------
  // Record that this was the last action, for trace readability.
  State.last_action' = UserSendReq
}

// Task 1d: Complete the action_user_recv_http_response predicate.
pred action_user_recv_http_response {
  // -------- Preconditions --------
  // The network must currently hold an HTTPResponse. We express this by
  // saying "there exists a response that is on the network". Since the
  // network holds at most one message, this also pins down which message
  // is being received.
  some resp : HTTPResponse | resp in State.http_network
  
  // -------- Effect --------
  // After this action, the network is empty — the message has been taken.
  no State.http_network'
  
  // -------- Frame conditions --------
  State.connection_send_data' = State.connection_send_data
  State.connection_recv_data' = State.connection_recv_data
  State.connection_for'       = State.connection_for
  
  // -------- Bookkeeping --------
  State.last_action' = UserRecvResp
}

// Task 1e: Complete the action_recv_http_request_and_acquire_connection predicate.
pred action_recv_http_request_and_acquire_connection {
  some c : Connection, req : HTTPRequest, d : UserData | {
    // -------- Preconditions --------
    // The request we're processing must actually be on the network.
    req in State.http_network

    // The request contents must be UserData, because the send buffer stores UserData.
    req.contents = d
    
    // The connection we pick must not currently be allocated to any user.
    no State.connection_for[c]
    
    // -------- Effects --------
    // The network is emptied: the request has been taken off the wire.
    no State.http_network'
    
    // Record that c is now allocated to the sender of req.
    State.connection_for' = State.connection_for + (c -> req.src)
    
    // Write the request's contents into c's send buffer.
    State.connection_send_data' = State.connection_send_data + (c -> d)
  }

  // -------- Frame conditions --------
  State.connection_recv_data' = State.connection_recv_data
  
  // -------- Bookkeeping --------
  State.last_action' = RecvReqAcquireConn
}

// Task 1f: Complete user_data_for_same_user and action_redis_process_connection.
pred user_data_for_same_user[d, d2 : UserData] {
  // d and d2 belong to the same user iff there exists a user
  // whose my_data set contains both data items.
  some u : User | d in u.my_data and d2 in u.my_data
}

pred action_redis_process_connection {
  some c : Connection, d, d2 : UserData | {
    // -------- Preconditions --------
    // The chosen connection has data waiting in its send buffer.
    c -> d in State.connection_send_data

    // Redis can write only if this connection's receive buffer is empty.
    no State.connection_recv_data[c]

    // Redis returns data belonging to the same user as the request data.
    user_data_for_same_user[d, d2]

    // -------- Effects --------
    // Remove the processed data from the send buffer.
    State.connection_send_data' = State.connection_send_data - (c -> d)

    // Write the returned data into the receive buffer.
    State.connection_recv_data' = State.connection_recv_data + (c -> d2)
  }

  // -------- Frame conditions --------
  State.http_network' = State.http_network
  State.connection_for' = State.connection_for

  // -------- Bookkeeping --------
  State.last_action' = RedisProcess
}

// Task 1g: Complete the action_release_connection_and_send_http_response predicate.
pred action_release_connection_and_send_http_response {
  some c : Connection, u : User, d : UserData, resp : HTTPResponse | {
    // -------- Preconditions --------
    // There must be response data in this connection's receive buffer.
    c -> d in State.connection_recv_data

    // The connection must currently be allocated to user u.
    c -> u in State.connection_for

    // The HTTP network must be empty before sending the response.
    no State.http_network

    // -------- Effects --------
    // Send an HTTPResponse to the user currently associated with the connection.
    resp.dest = u
    resp.contents = d
    State.http_network' = resp

    // Release the connection and clear its receive buffer.
    State.connection_for' = State.connection_for - (c -> u)
    State.connection_recv_data' = State.connection_recv_data - (c -> d)
  }

  // -------- Frame conditions --------
  State.connection_send_data' = State.connection_send_data

  // -------- Bookkeeping --------
  State.last_action' = ReleaseConnSendResp
}

// Task 1h: Complete the action_user_request_cancelled predicate.
pred action_user_request_cancelled {
  some c : Connection, u : User, resp : HTTPResponse | {
    // -------- Preconditions --------
    // The connection must currently be allocated to user u.
    c -> u in State.connection_for

    // The HTTP network must be empty before sending the cancellation response.
    no State.http_network

    // -------- Effects --------
    // Send a cancellation response to the user.
    resp.dest = u
    resp.contents = DataRequestCancelled
    State.http_network' = resp

    // Vulnerable behaviour:
    // The connection is released, but its send/recv buffers are not cleared.
    State.connection_for' = State.connection_for - (c -> u)
  }

  // -------- Frame conditions --------
  State.connection_send_data' = State.connection_send_data
  State.connection_recv_data' = State.connection_recv_data

  // -------- Bookkeeping --------
  State.last_action' = RequestCancelled
}

// =============================================================================
// Task 2: Discover the Vulnerability
// =============================================================================

// Task 2a: Write your NoDataLeak assertion and check command here.

assert NoDataLeak {
  always {
    all resp : State.http_network & HTTPResponse | {
      no ((User - resp.dest).my_data & resp.contents)
    }
  }
}

check NoDataLeak for exactly 0 BugFixed,
  exactly 2 User, exactly 2 UserData,
  exactly 1 Connection, exactly 2 HTTPRequest, exactly 2 HTTPResponse,
  9 steps

// Task 2b: Write your vulnerability run command here, with comments explaining
// the sequence of events and why the vulnerability arises.

// Vulnerability sequence:
// 1. User A sends an HTTPRequest carrying A-owned data.
// 2. The frontend receives A's request, allocates the only Connection to A,
//    and writes A's data to the Connection's send buffer.
// 3. Redis processes the send buffer and writes A-owned response data into
//    the same Connection's recv buffer.
// 4. A's request is cancelled. In the vulnerable model, cancellation releases
//    the Connection but does not clear the recv buffer, so A-owned data remains
//    in an unallocated Connection.
// 5. User A receives the cancellation response, making the HTTP network empty.
// 6. User B sends a new HTTPRequest.
// 7. The frontend acquires the same Connection for B because it is currently
//    unallocated.
// 8. The frontend releases the Connection and sends an HTTPResponse using the
//    stale recv-buffer data. Since the Connection is now allocated to B, the
//    stale A-owned data is sent as an HTTPResponse destined for B.
run vulnerability {
  no BugFixed

  (
    action_user_send_http_request;
    action_recv_http_request_and_acquire_connection;
    action_redis_process_connection;
    action_user_request_cancelled;
    action_user_recv_http_response;
    action_user_send_http_request;
    action_recv_http_request_and_acquire_connection;
    action_release_connection_and_send_http_response
  )
} for exactly 0 BugFixed,
  exactly 2 User, exactly 2 UserData,
  exactly 1 Connection, exactly 2 HTTPRequest, exactly 2 HTTPResponse,
  9 steps
// =============================================================================
// Task 3: Diagnose the Root Cause
// =============================================================================

// Task 3a: Write your inv predicate and check command here.

// FILL IN HERE


// Task 3b: Write a comment explaining (i) which action predicate causes
// the invariant to be violated and what it fails to do, and (ii) how
// the resulting violation enables the data leakage vulnerability.

// FILL IN HERE


// =============================================================================
// Task 4: Fix and Verify
// =============================================================================

// Task 4a: Using your analysis from Task 3, modify the action predicate
// (above) that is the root cause of the vulnerability to fix the problem.
// Use the BugFixed sig as a guard (see the assignment spec for details).
// (No new code goes here — modify the predicate definition above.)

// Task 4b: Write check commands to verify that when some BugFixed,
// NoDataLeak holds and inv is maintained.

// FILL IN HERE


// Task 4c(i): Discuss your choice of bounds for the verification checks
// in Task 4b. What behaviours are covered? What confidence does a
// successful check provide? What are the limitations of bounded verification?

// FILL IN HERE


// Task 4c(ii): Identify at least one simplification or abstraction in this
// model that could mean a real-world vulnerability goes undetected, and
// explain concretely what kind of vulnerability or behaviour it could miss.

// FILL IN HERE


// --------------- test ---------------------

// for 1a
// Sanity check: the model is still satisfiable with the disjointness fact.
// We expect to find an instance where multiple users each have their own data.
run { 
  some u1, u2 : User | u1 != u2 
  some User.my_data  // at least some users have data
} for 3

check { 
  all u1, u2 : User | u1 != u2 implies no (u1.my_data & u2.my_data)
} for 5


//for 1b
run { } for 3 but 1 steps

//for 1c
run { 
  eventually action_user_send_http_request 
} for 5 but 3 steps

//for 1d
run { 
  eventually action_user_recv_http_response 
} for 5 but 8 steps


// for 13
run { 
  eventually action_recv_http_request_and_acquire_connection 
} for 5 but 5 steps


