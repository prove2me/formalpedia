-- Prove2me | solution 1 for Hadamard668.intDot_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:10:17.815737+00:00
-- url     : https://prove2.me/submissions/d5e0f2b2-2625-455b-8681-df8269188bdf

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution (x y : ℤ) (xs ys : List ℤ) :
    intDot (x :: xs) (y :: ys) = x * y + intDot xs ys := by
  rfl
end Hadamard668
