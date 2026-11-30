-- Prove2me | solution 1 for Nikodym.LowerBound.natDegree_sub_comp_X_sub_C_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:49:34.324288+00:00
-- url     : https://prove2.me/submissions/9d610686-ac62-43d3-9da4-226e9605a279

import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
import Theorems.hex_2c.hex_db.Thm_Polynomial_coeff_sub_comp_X_sub_C


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {N : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {p : Polynomial ℚ} {n : ℕ} (hp : p.natDegree ≤ n + 1)
    (e : ℚ) : (p - p.comp (Polynomial.X - Polynomial.C e)).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro M hM
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  rw [Polynomial.coeff_sub_comp_X_sub_C (hp.trans (by omega)) e,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
end Nikodym.LowerBound
