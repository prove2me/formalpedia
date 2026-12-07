-- Prove2me | solution 2 for Hadamard668.topTopList_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:20.76134+00:00
-- url     : https://prove2.me/submissions/a037f04b-68b0-45f4-9dee-20e759d4fade

import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution : topTopCheckList = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
