-- Prove2me | solution 4 for Hadamard668.topCoreList_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:58:44.459395+00:00
-- url     : https://prove2.me/submissions/e6b0ba38-6d88-4b5e-8be8-1362d0ebea32

import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : topCoreCheckList = true := by
  first | rfl | decide
