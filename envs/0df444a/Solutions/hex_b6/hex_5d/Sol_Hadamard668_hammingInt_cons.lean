-- Prove2me | solution 1 for Hadamard668.hammingInt_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:32:12.812518+00:00
-- url     : https://prove2.me/submissions/8ba51b7c-a9a9-4675-a7f4-a8953972a581

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution (x y : ℤ) (xs ys : List ℤ) :
    hammingInt (x :: xs) (y :: ys) =
      (if x == y then 0 else 1) + hammingInt xs ys := by
  rfl
end Hadamard668
