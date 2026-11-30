-- Prove2me | solution 1 for Hadamard668.topCoreList_check
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:03:16.190926+00:00
-- url     : https://prove2.me/submissions/ec4fd9c6-7602-45fe-9faa-10c2e237a6e8

import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
namespace Hadamard668
theorem _root_.solution : topCoreCheckList = true := by
  decide
end Hadamard668
