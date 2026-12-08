-- Prove2me | solution 3 for Hadamard668.intDot_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:55:00.138464+00:00
-- url     : https://prove2.me/submissions/ab739cd1-b68d-4286-a614-4fe565391267

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
theorem solution (x y : ℤ) (xs ys : List ℤ) :
    intDot (x :: xs) (y :: ys) = x * y + intDot xs ys := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold intDot; first | rfl | omega | ring | norm_num | simp_all | grind)
