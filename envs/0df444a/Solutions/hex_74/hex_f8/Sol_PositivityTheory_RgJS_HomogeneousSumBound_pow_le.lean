-- Prove2me | solution 1 for PositivityTheory.RgJS.HomogeneousSumBound.pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:35:02.646786+00:00
-- url     : https://prove2.me/submissions/37f7d25f-6a97-40c3-9144-3570d0278631

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_d2.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_PolynomialGeometricSums_HomogeneousSumBound
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.HomogeneousSumBound
namespace PositivityTheory.RgJS.HomogeneousSumBound
theorem _root_.solution (A : ℝ) (hA : 0 < A) (p l k : ℕ) (h1 : p ≤ l + k) (h2 : l ≤ p + k) :
    A ^ p ≤ A ^ l * max A A⁻¹ ^ k := by
  set M := max A A⁻¹ with hM
  have hM1 : 1 ≤ M := by
    rcases le_total 1 A with h | h
    · exact h.trans (le_max_left _ _)
    · exact ((one_le_inv₀ hA).2 h).trans (le_max_right _ _)
  have hAM : A ≤ M := le_max_left _ _
  have hAiM : A⁻¹ ≤ M := le_max_right _ _
  have hl : 0 ≤ A ^ l := by positivity
  rcases le_total l p with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add]
    refine mul_le_mul_of_nonneg_left ?_ hl
    calc A ^ d ≤ M ^ d := pow_le_pow_left₀ hA.le hAM d
      _ ≤ M ^ k := pow_le_pow_right₀ hM1 (by omega)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : A ^ p = A ^ (p + d) * A⁻¹ ^ d := by
      rw [pow_add, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hA.ne'), mul_one]
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc A⁻¹ ^ d ≤ M ^ d := pow_le_pow_left₀ (by positivity) hAiM d
      _ ≤ M ^ k := pow_le_pow_right₀ hM1 (by omega)
end PositivityTheory.RgJS.HomogeneousSumBound
