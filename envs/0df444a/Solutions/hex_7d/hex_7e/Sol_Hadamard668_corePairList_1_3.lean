-- Prove2me | solution 1 for Hadamard668.corePairList_1_3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:57:28.151808+00:00
-- url     : https://prove2.me/submissions/235cb8d0-af0d-4617-a34c-ae5386aa9d95

import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
namespace Hadamard668
theorem _root_.solution : corePairCheckList 1 3 = true := by
  decide
end Hadamard668
