-- Prove2me | solution 1 for GlobalTheory.SchwClm.clm_integral_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:05:28.20307+00:00
-- url     : https://prove2.me/submissions/2dc0c3a1-5775-44a2-9eac-48ed6062c27e

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_ad.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfDerivs
import Theorems.hex_cb.hex_89.Thm_GlobalTheory_SchwClm_toWeighted_apply
import Theorems.hex_05.hex_b6.Thm_GlobalTheory_SchwClm_finset_sup_le_norm_toWeighted
import Theorems.hex_90.hex_9e.Thm_GlobalTheory_SchwInt_integrable_of_zero_outside
import Theorems.hex_50.hex_72.Thm_GlobalTheory_SchwInt_iterEvalCLM_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SchwInt.iterEvalCLM_apply



set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.SchwClm
namespace GlobalTheory.SchwClm
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Type} [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
    (μ : Measure P) [IsFiniteMeasureOnCompacts μ]
    (G : P → SchwartzMap V ℂ) (hG : Continuous G) (C : Set P) (hCc : IsCompact C)
    (h0 : ∀ p ∉ C, G p = 0)
    (S : SchwartzMap V ℂ) (hS : ∀ (n : ℕ) (x : V), iteratedFDeriv ℝ n S x = ∫ p, iteratedFDeriv ℝ n (G p) x ∂μ)
    (l : SchwartzMap V ℂ →L[ℂ] ℂ) : l S = ∫ p, l (G p) ∂μ := by
  classical
  obtain ⟨s, c, -, hc⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ V ℂ)
    ((normSeminorm ℂ ℂ).comp l.toLinearMap) (continuous_norm.comp l.continuous)
  set T : SchwartzMap V ℂ →L[ℂ] WeightedTarget V s := toWeighted s with hTdef
  have hlT : ∀ f, ‖l f‖ ≤ (c : ℝ) * ‖T f‖ := by
    intro f
    have h1 := hc f
    rw [Seminorm.smul_apply, NNReal.smul_def, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (finset_sup_le_norm_toWeighted s f) c.2)
  set T' : SchwartzMap V ℂ →ₗ[ℂ] WeightedTarget V s := T.toLinearMap
  have hker : LinearMap.ker T' ≤ LinearMap.ker l.toLinearMap := by
    intro f hf
    rw [LinearMap.mem_ker] at hf ⊢
    have h := hlT f
    have hf' : T f = 0 := hf
    rw [hf', norm_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  let l₀ : LinearMap.range T' →ₗ[ℂ] ℂ :=
    (LinearMap.ker T').liftQ l.toLinearMap hker ∘ₗ T'.quotKerEquivRange.symm.toLinearMap
  have hl₀ : ∀ f, l₀ ⟨T f, f, rfl⟩ = l f := by
    intro f
    have e : T'.quotKerEquivRange (Submodule.Quotient.mk f) = ⟨T f, f, rfl⟩ :=
      Subtype.ext (LinearMap.quotKerEquivRange_apply_mk T' f)
    simp only [l₀, LinearMap.comp_apply, LinearEquiv.coe_coe, ← e, LinearEquiv.symm_apply_apply,
      Submodule.liftQ_apply, ContinuousLinearMap.coe_coe]
  have hbd : ∀ y : LinearMap.range T', ‖l₀ y‖ ≤ (c : ℝ) * ‖y‖ := by
    intro y
    obtain ⟨f, hf⟩ := y.2
    have hy : y = ⟨T f, f, rfl⟩ := Subtype.ext hf.symm
    rw [hy, hl₀ f]
    exact hlT f
  obtain ⟨L, hL, -⟩ := exists_extension_norm_eq (LinearMap.range T') (l₀.mkContinuous c hbd)
  have hLT : ∀ f, L (T f) = l f := by
    intro f
    rw [hL ⟨T f, f, rfl⟩, LinearMap.mkContinuous_apply, hl₀]
  have hint : Integrable (fun p => T (G p)) μ :=
    GlobalTheory.SchwInt.integrable_of_zero_outside μ (T.continuous.comp hG) hCc
      (fun p hp => by simp [h0 p hp])
  have hTS : T S = ∫ p, T (G p) ∂μ := by
    funext i
    have hi : (∫ p, T (G p) ∂μ) i = ∫ p, T (G p) i ∂μ :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun j : s =>
        BoundedContinuousFunction V (ContinuousMultilinearMap ℝ (fun _ : Fin j.1.2 => V) ℂ)) i).integral_comp_comm
          hint).symm
    have hint_i : Integrable (fun p => T (G p) i) μ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun j : s =>
        BoundedContinuousFunction V (ContinuousMultilinearMap ℝ (fun _ : Fin j.1.2 => V) ℂ)) i).integrable_comp hint
    rw [hi]
    ext1 x
    rw [← BoundedContinuousFunction.evalCLM_apply ℂ x (∫ p, T (G p) i ∂μ),
      ← ContinuousLinearMap.integral_comp_comm _ hint_i]
    simp only [BoundedContinuousFunction.evalCLM_apply, hTdef, toWeighted_apply, weightedDeriv_apply,
      GlobalTheory.SchwInt.iterEvalCLM_apply]
    rw [integral_smul, hS]
  rw [← hLT S, hTS, ← ContinuousLinearMap.integral_comp_comm L hint]
  simp_rw [hLT]
end GlobalTheory.SchwClm
