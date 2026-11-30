-- Prove2me | solution 1 for Nikodym.LowerBound.natDegree_lowerPoly_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:34:05.912928+00:00
-- url     : https://prove2.me/submissions/cd6ff1d8-9cf6-4a29-af3f-3b0fd02c5e14

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Theorems.hex_09.hex_12.Thm_Nikodym_LowerBound_natDegree_choosePoly
import Theorems.hex_12.hex_88.Thm_Polynomial_natDegree_comp_X_sub_C


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (k : ℕ) {Δ : ℕ} (e : Fin Δ → ℕ) :
    (lowerPoly k e).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun i _ ↦ by
    rw [natDegree_comp_X_sub_C, natDegree_choosePoly]
end Nikodym.LowerBound
