-- Prove2me | solution 2 for Hadamard668.intDot_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:35:08.071905+00:00
-- url     : https://prove2.me/submissions/d3d5ae59-50f8-43bb-982c-f333805f0cdf

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
theorem solution (x y : ℤ) (xs ys : List ℤ) :
    intDot (x :: xs) (y :: ys) = x * y + intDot xs ys := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
