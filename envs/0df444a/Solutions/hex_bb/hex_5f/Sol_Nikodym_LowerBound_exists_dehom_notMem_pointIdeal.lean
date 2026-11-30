-- Prove2me | solution 1 for Nikodym.LowerBound.exists_dehom_notMem_pointIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:26:11.637123+00:00
-- url     : https://prove2.me/submissions/9ce94352-beeb-4a74-b399-503739d6525c

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Theorems.hex_5c.hex_f6.Thm_Nikodym_LowerBound_exists_eval_ne_zero
import Theorems.hex_e3.hex_d8.Thm_Nikodym_LowerBound_eq_zero_of_dehom_eq_zero

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {k : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution [Infinite K] {γ : ℕ} {c : MvPolynomial (Fin (k + 1)) K}
    (hc : c.IsHomogeneous γ) (hc0 : c ≠ 0) : ∃ a : Fin k → K, dehom c ∉ pointIdeal a := by
  have hne : dehom c ≠ 0 := fun h ↦ hc0 (eq_zero_of_dehom_eq_zero hc h)
  obtain ⟨a, ha⟩ := exists_eval_ne_zero hne
  exact ⟨a, fun h ↦ ha (mem_pointIdeal.mp h)⟩
end Nikodym.LowerBound
