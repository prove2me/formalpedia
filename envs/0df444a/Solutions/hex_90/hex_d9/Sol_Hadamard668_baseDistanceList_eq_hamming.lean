-- Prove2me | solution 1 for Hadamard668.baseDistanceList_eq_hamming
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:01:40.425034+00:00
-- url     : https://prove2.me/submissions/17a94994-951c-4156-a06e-319e9469b659

import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
import Mathlib
import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
namespace Hadamard668
theorem _root_.solution {a b q k : Nat} {right : Bool}
    (hk : k < 166) :
    baseDistanceList a b q right k =
      hammingInt ((bases668[a]!)[q]!)
        (shiftList right k ((bases668[b]!)[q]!)) := by
  simp [baseDistanceList, baseListTable, hk]
end Hadamard668
