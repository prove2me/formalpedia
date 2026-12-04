-- Prove2me | solution 1 for PositivityTheory.Mix.Real.implN
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:24:23.190735+00:00
-- url     : https://prove2.me/submissions/8be413a6-e617-468d-a442-f83910e0d35d

import Mathlib
import Definitions.hex_92.hex_de.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_RealSt
import Definitions.hex_67.hex_23.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MCReal
import Theorems.hex_e8.hex_6d.Thm_PositivityTheory_Mix_Real_ee_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Mix PositivityTheory.Mix.Real
open SchwartzMap MeasureTheory FourierTransform
open scoped RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
omit [MeasurableSpace V] [BorelSpace V]
private theorem ee_zero : ee 0 = 1 := by simp [ee]

private theorem ee_temp : ee.HasTemperateGrowth := by
  have hc : Real.cos.HasTemperateGrowth := ⟨Real.contDiff_cos, fun n => ⟨0, 1, fun x => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; simpa using Real.abs_iteratedDeriv_cos_le_one n x⟩⟩
  have hs : Real.sin.HasTemperateGrowth := ⟨Real.contDiff_sin, fun n => ⟨0, 1, fun x => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; simpa using Real.abs_iteratedDeriv_sin_le_one n x⟩⟩
  have hl : (fun t : ℝ => -(2 * Real.pi) * t).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).mul Function.HasTemperateGrowth.id'
  have e : ee = fun t => ((Real.cos (-(2 * Real.pi) * t) : ℝ) : ℂ) + ((Real.sin (-(2 * Real.pi) * t) : ℝ) : ℂ) * Complex.I := by
    funext t
    rw [ee, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    congr 1; push_cast; ring
  rw [e]
  exact (Complex.ofRealCLM.hasTemperateGrowth.comp (hc.comp hl)).add
    ((Complex.ofRealCLM.hasTemperateGrowth.comp (hs.comp hl)).mul (Function.HasTemperateGrowth.const _))

theorem solution (Q : V →ₗ[ℝ] V) (h : ∀ x y, ⟪x, Q y⟫ = ⟪y, Q x⟫) : Impl fun w : V × V => (w.1, w.2 + Q w.1) := by
  have hq : ∀ c : ℝ, (fun x : V => ee (c * ⟪x, Q x⟫)).HasTemperateGrowth := fun c =>
    ee_temp.comp ((Function.HasTemperateGrowth.const c).mul ((innerSL ℝ).bilinear_hasTemperateGrowth
      Function.HasTemperateGrowth.id' (LinearMap.toContinuousLinearMap Q).hasTemperateGrowth))
  have hi : ∀ c : ℝ, ∀ f : 𝓢(V, ℂ), smulLeftCLM ℂ (fun x : V => ee (-c * ⟪x, Q x⟫))
      (smulLeftCLM ℂ (fun x : V => ee (c * ⟪x, Q x⟫)) f) = f := fun c f => by
    ext x
    rw [smulLeftCLM_apply_apply (hq _), smulLeftCLM_apply_apply (hq _), smul_smul, ← ee_add]
    simp [ee_zero]
  refine ⟨ContinuousLinearEquiv.equivOfInverse (smulLeftCLM ℂ fun x : V => ee (-(1 / 2) * ⟪x, Q x⟫))
    (smulLeftCLM ℂ fun x : V => ee (- -(1 / 2) * ⟪x, Q x⟫)) (hi _) (fun f => by simpa using hi (1 / 2) f), fun w f g H x => ?_⟩
  simp only [ContinuousLinearEquiv.equivOfInverse_apply, smulLeftCLM_apply_apply (hq _), smul_eq_mul]
  rw [H x, ← mul_assoc, ← mul_assoc, ← ee_add, ← ee_add]
  congr 2
  simp only [map_add, inner_add_left, inner_add_right, h w.1 x]
  ring
