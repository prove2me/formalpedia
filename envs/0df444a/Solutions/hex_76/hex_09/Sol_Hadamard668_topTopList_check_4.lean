-- Prove2me | solution 4 for Hadamard668.topTopList_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:58:44.269948+00:00
-- url     : https://prove2.me/submissions/0d094af9-00fa-4aac-880c-02b72a066918

import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : topTopCheckList = true := by
  first | rfl | decide
