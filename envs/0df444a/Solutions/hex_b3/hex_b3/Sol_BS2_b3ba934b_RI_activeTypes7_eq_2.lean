-- Prove2me | solution 2 for BS2_b3ba934b_RI_activeTypes7_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:24:13.557668+00:00
-- url     : https://prove2.me/submissions/7c120371-38ac-4d05-a4aa-c430a1e957d5

import Definitions.hex_0a.hex_b0.Def_BS2_b3ba934b_Endpoint40RecordTreeData
import Definitions.hex_3c.hex_71.Def_BS2_b3ba934b_RecordChunking
set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
open ThreeBoundEndpoint40Records ThreeBoundRecordLookup
theorem solution : ThreeBoundRecordLookup.activeTypes 7 = [
[5,5,5,5,5,5,5]] := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
