-- Prove2me | solution 1 for Hadamard668.corePairList_0_3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:56:08.918794+00:00
-- url     : https://prove2.me/submissions/5dbea469-55c6-48a2-967d-a7649ab6b3a3

import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
namespace Hadamard668
theorem _root_.solution : corePairCheckList 0 3 = true := by
  decide
end Hadamard668
