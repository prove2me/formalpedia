-- Prove2me | solution 1 for GlobalTheory.exists_pos_mul_sq_norm_le_re_of_posDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:40:52.1772+00:00
-- url     : https://prove2.me/submissions/ecdbe5d8-0581-45ba-b086-2b493a96ae46

import Mathlib
import Definitions.hex_cb.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefUniformBoundsNearPoint
import Theorems.hex_79.hex_2e.Thm_GlobalTheory_re_star_dotProduct_mulVec_ofReal_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Topology ComplexOrder
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {n : Type} [Fintype n] (A : Matrix n n ℂ)
    (hA : A.PosDef) : ∃ m : ℝ, 0 < m ∧ ∀ u : n → ℂ, m * ‖u‖ ^ 2 ≤ (star u ⬝ᵥ A *ᵥ u).re := by
  set f : (n → ℂ) → ℝ := fun u => (star u ⬝ᵥ A *ᵥ u).re with hf
  have hfc : Continuous f := by
    simp only [hf]
    fun_prop
  have hsc : ∀ u : n → ℂ, u ≠ 0 →
      ‖((‖u‖⁻¹ : ℝ) : ℂ) • u‖ = 1 ∧ f u = ‖u‖ ^ 2 * f (((‖u‖⁻¹ : ℝ) : ℂ) • u) := by
    intro u hu
    have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]
    · simp only [hf]
      rw [re_star_dotProduct_mulVec_ofReal_smul]
      field_simp
  by_cases hne : (Metric.sphere (0 : n → ℂ) 1).Nonempty
  · obtain ⟨v, hv, hmin⟩ := (isCompact_sphere (0 : n → ℂ) 1).exists_isMinOn hne hfc.continuousOn
    have hv0 : v ≠ 0 := by
      intro h
      rw [h, mem_sphere_iff_norm, sub_zero, norm_zero] at hv
      exact zero_ne_one hv
    refine ⟨f v, ?_, fun u => ?_⟩
    · have := hA.re_dotProduct_pos hv0
      simpa [hf] using this
    · by_cases hu : u = 0
      · subst hu
        simp [hf]
      · obtain ⟨h1, h2⟩ := hsc u hu
        have hw : ((‖u‖⁻¹ : ℝ) : ℂ) • u ∈ Metric.sphere (0 : n → ℂ) 1 := by
          rw [mem_sphere_iff_norm, sub_zero]; exact h1
        have := hmin hw
        change f u ≥ _
        rw [h2, mul_comm]
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  · refine ⟨1, one_pos, fun u => ?_⟩
    by_cases hu : u = 0
    · subst hu
      simp
    · exact absurd ⟨_, by rw [mem_sphere_iff_norm, sub_zero]; exact (hsc u hu).1⟩ hne
end GlobalTheory
