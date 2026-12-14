-- Prove2me | solution 2 for BS2_b3ba934b_RI_Batch_914c0258c256
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:17:26.789973+00:00
-- url     : https://prove2.me/submissions/326853cc-7ef1-4332-8ea1-956f387a72a6

import Definitions.hex_0a.hex_b0.Def_BS2_b3ba934b_Endpoint40RecordTreeData
import Definitions.hex_3c.hex_71.Def_BS2_b3ba934b_RecordChunking
set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
open ThreeBoundEndpoint40Records ThreeBoundRecordLookup
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : (ThreeBoundRecordLookup.checkTypes ThreeBoundEndpoint40Records.tree [0,5,5,5,5,5]=true) ∧ True := by
  first | rfl | decide
