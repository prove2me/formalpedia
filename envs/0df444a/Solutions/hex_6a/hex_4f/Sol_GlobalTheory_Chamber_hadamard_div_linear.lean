-- Prove2me | solution 1 for GlobalTheory.Chamber.hadamard_div_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:25:42.055864+00:00
-- url     : https://prove2.me/submissions/670d65f8-81ad-442e-8c75-8cdae6fea6b9

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothVanishingHyperplaneFactor
import Theorems.hex_3d.hex_f0.Thm_GlobalTheory_Chamber_contDiff_intervalIntegral_unit
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff Classical
open GlobalTheory GlobalTheory.Chamber
namespace GlobalTheory.Chamber
theorem _root_.solution {k : ℕ} (b : A0 k) (N : A0 k → ℂ) (hb : b ≠ 0) (hN : ContDiff ℝ ∞ N)
    (hz : ∀ x, ⟪x, b⟫_ℝ = 0 → N x = 0) :
    ∃ F : A0 k → ℂ, ContDiff ℝ ∞ F ∧ ∀ x, N x = (⟪x, b⟫_ℝ : ℂ) * F x := by
  set e : A0 k := (‖b‖ ^ 2)⁻¹ • b with he
  have heb : ⟪e, b⟫_ℝ = 1 := by
    have hb2 : (‖b‖ ^ 2 : ℝ) ≠ 0 := by positivity
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, inv_mul_cancel₀ hb2]
  have hdN : ContDiff ℝ ∞ (fderiv ℝ N) := hN.fderiv_right (by simp)
  have hD : Differentiable ℝ N := hN.differentiable (by simp)
  let γ : A0 k → ℝ → A0 k := fun x t => x - ⟪x, b⟫_ℝ • e + t • (⟪x, b⟫_ℝ • e)
  refine ⟨fun x => ∫ t in (0 : ℝ)..1, fderiv ℝ N (γ x t) e, ?_, ?_⟩
  · refine contDiff_intervalIntegral_unit (Φ := fun q : A0 k × ℝ => fderiv ℝ N (γ q.1 q.2) e) ?_
    have hγ : ContDiff ℝ ∞ fun q : A0 k × ℝ => γ q.1 q.2 := by
      have hi : ContDiff ℝ ∞ fun q : A0 k × ℝ => ⟪q.1, b⟫_ℝ := contDiff_fst.inner ℝ contDiff_const
      exact (contDiff_fst.sub (hi.smul contDiff_const)).add (contDiff_snd.smul (hi.smul contDiff_const))
    exact (hdN.comp hγ).clm_apply contDiff_const
  · intro x
    set s : ℝ := ⟪x, b⟫_ℝ with hs
    have hy : ⟪x - s • e, b⟫_ℝ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, heb, hs]; ring
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => N (x - s • e + t • (s • e))) (fderiv ℝ N (γ x t) (s • e)) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => x - s • e + t • (s • e)) (s • e) t := by
        simpa using ((hasDerivAt_id t).smul_const (s • e)).const_add (x - s • e)
      exact (hD _).hasFDerivAt.comp_hasDerivAt t h1
    have hcont : Continuous fun t : ℝ => fderiv ℝ N (γ x t) (s • e) := by
      have : Continuous fun t : ℝ => γ x t := by fun_prop
      exact ((hdN.continuous.comp this).clm_apply continuous_const)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
    simp only [zero_smul, add_zero, one_smul, sub_add_cancel] at hftc
    rw [hz _ hy, sub_zero] at hftc
    rw [← hftc]
    simp_rw [ContinuousLinearMap.map_smul, Complex.real_smul]
    rw [intervalIntegral.integral_const_mul]
end GlobalTheory.Chamber
