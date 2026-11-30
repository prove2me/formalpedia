-- Prove2me | solution 1 for Hadamard668.corePairList_3_3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:59:33.19782+00:00
-- url     : https://prove2.me/submissions/f0951099-2037-45d4-b971-082e55c9af24

import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
namespace Hadamard668
theorem _root_.solution : corePairCheckList 3 3 = true := by
  decide
end Hadamard668
