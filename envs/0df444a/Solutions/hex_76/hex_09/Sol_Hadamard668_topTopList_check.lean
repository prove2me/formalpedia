-- Prove2me | solution 1 for Hadamard668.topTopList_check
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:03:55.983438+00:00
-- url     : https://prove2.me/submissions/5f00218c-255a-4a54-9e37-aa701f4c69e1

import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
namespace Hadamard668
theorem _root_.solution : topTopCheckList = true := by
  decide
end Hadamard668
