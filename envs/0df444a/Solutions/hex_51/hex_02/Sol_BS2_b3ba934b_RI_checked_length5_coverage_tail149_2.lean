-- Prove2me | solution 2 for BS2_b3ba934b_RI_checked_length5_coverage_tail149
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:18:12.382696+00:00
-- url     : https://prove2.me/submissions/f5d76376-dbf0-4162-b240-4f4a9e7faf07

import Definitions.hex_0a.hex_b0.Def_BS2_b3ba934b_Endpoint40RecordTreeData
import Definitions.hex_3c.hex_71.Def_BS2_b3ba934b_RecordChunking
set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
open ThreeBoundEndpoint40Records ThreeBoundRecordLookup
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : (([[5,5,7,7,7],[5,6,7,7,7],[5,7,7,7,7],[7,7,7,7,7]] : List (List ThreeBoundQ2.Kind)).all (ThreeBoundRecordLookup.checkTypes ThreeBoundEndpoint40Records.tree))=true := by
  first | rfl | decide
