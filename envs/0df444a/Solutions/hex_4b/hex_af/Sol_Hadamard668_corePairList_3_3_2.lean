-- Prove2me | solution 2 for Hadamard668.corePairList_3_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:23.683642+00:00
-- url     : https://prove2.me/submissions/7538ce5c-643b-4a74-a975-2310b4270068

import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution : corePairCheckList 3 3 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
