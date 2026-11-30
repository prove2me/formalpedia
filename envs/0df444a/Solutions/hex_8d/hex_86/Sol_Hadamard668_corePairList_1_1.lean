-- Prove2me | solution 1 for Hadamard668.corePairList_1_1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:56:51.311069+00:00
-- url     : https://prove2.me/submissions/33f50593-791b-4afb-8f2d-b91819985af9

import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
namespace Hadamard668
theorem _root_.solution : corePairCheckList 1 1 = true := by
  decide
end Hadamard668
