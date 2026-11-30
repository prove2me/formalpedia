-- Prove2me | solution 1 for Nikodym.LowerBound.degree_lineIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:00:47.911375+00:00
-- url     : https://prove2.me/submissions/aee1fc86-ee8d-457d-b77f-9da4eb7a483a

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Theorems.hex_14.hex_98.Thm_Nikodym_LowerBound_affineHilbertPoly_lineIdeal

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (b : Fin d → K) {v : Fin d → K} (hv : v ≠ 0) :
    degree (lineIdeal b v) = 1 := by
  rw [degree, affineHilbertPoly_lineIdeal b hv, leadingCoeff_X_add_C, natDegree_X_add_C,
    Nat.factorial_one, Nat.cast_one, one_mul, Nat.floor_one]
end Nikodym.LowerBound
