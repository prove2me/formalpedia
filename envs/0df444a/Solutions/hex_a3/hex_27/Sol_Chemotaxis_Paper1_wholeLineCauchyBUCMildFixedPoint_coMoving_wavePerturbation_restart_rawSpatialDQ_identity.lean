-- Prove2me | solution 1 for Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_restart_rawSpatialDQ_identity
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:44:47.664752+00:00
-- url     : https://prove2.me/submissions/2ab0576e-1c0f-40e8-b683-24148a5733a0

import Definitions.hex_41.hex_f9.Def_Chemotaxis_Paper1_WavePositiveLeftEndpoint
import Definitions.hex_26.hex_4c.Def_Chemotaxis_Paper1_WholeLineCauchySemigroupRestart
import Definitions.hex_96.hex_61.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityPositiveRestartDQ
import Definitions.hex_a3.hex_83.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQIdentity
import Mathlib
import Theorems.hex_61.hex_28.Thm_Chemotaxis_Paper1_bounded_solution_unique_of_iteratedDeriv_two_eq
import Theorems.hex_46.hex_b9.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_restart_identity
import Theorems.hex_c3.hex_01.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_restart_spatialDQ_identity

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
theorem HasWaveUpperTailBound.isBddFun
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) :
    IsBddFun U := by
  refine ⟨MChi p, ?_⟩
  intro x
  rw [abs_of_nonneg (h.pos x).le]
  exact h.le_MChi x
theorem HasWaveUpperTailBound.isCUnifBdd_of_continuous
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) (hU_cont : Continuous U) :
    IsCUnifBdd U :=
  ⟨hU_cont, h.isBddFun⟩
theorem HasWaveUpperTailBound.inWaveTrapSet
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) (hU : IsCUnifBdd U) :
    InWaveTrapSet (kappa c) (MChi p) U := by
  refine ⟨hU, ?_⟩
  intro x
  exact ⟨(h.pos x).le, by simpa [upperBarrier] using (h x).2⟩
theorem Lemma_5_1_signal_bound_for_frozenElliptic
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hbound : HasWaveUpperTailBound p c U) :
    ∀ x,
      |frozenElliptic p U x| ≤ (MChi p) ^ p.γ ∧
        |deriv (frozenElliptic p U) x| ≤ (MChi p) ^ p.γ := by
  intro x
  have hM_pos : 0 < MChi p :=
    lt_of_lt_of_le (hbound.pos 0) (hbound.le_MChi 0)
  have htrap : InWaveTrapSet (kappa c) (MChi p) U :=
    hbound.inWaveTrapSet hU
  have hU_nonneg : ∀ y, 0 ≤ U y := fun y => (hbound.pos y).le
  have hV_nonneg : 0 ≤ frozenElliptic p U x :=
    frozenElliptic_nonneg p hU_nonneg x
  have hV_le : frozenElliptic p U x ≤ (MChi p) ^ p.γ :=
    frozenElliptic_le_rpow_of_inWaveTrapSet p hM_pos htrap x
  have hV_abs : |frozenElliptic p U x| ≤ (MChi p) ^ p.γ := by
    simpa [abs_of_nonneg hV_nonneg] using hV_le
  have hV_deriv_abs :
      |deriv (frozenElliptic p U) x| ≤ frozenElliptic p U x :=
    frozenElliptic_deriv_abs_le p hU hU_nonneg x
  exact ⟨hV_abs, le_trans hV_deriv_abs hV_le⟩
/-- W = V - FE is C² globally if V and FE both are. -/
theorem W_C2_globally_of_V_C2_globally
    {V FE : ℝ → ℝ}
    (hV_diff : Differentiable ℝ V)
    (hV_deriv_diff : Differentiable ℝ (deriv V))
    (hFE_diff : Differentiable ℝ FE)
    (hFE_deriv_diff : Differentiable ℝ (deriv FE)) :
    Differentiable ℝ (fun y => V y - FE y) ∧
    Differentiable ℝ (deriv (fun y => V y - FE y)) := by
  refine ⟨hV_diff.sub hFE_diff, ?_⟩
  have h_deriv_eq : deriv (fun y => V y - FE y) = fun y => deriv V y - deriv FE y := by
    funext y
    exact deriv_sub (hV_diff y) (hFE_diff y)
  rw [h_deriv_eq]
  exact hV_deriv_diff.sub hFE_deriv_diff
/-- frozenElliptic is bounded (signal bound from Lemma 5.1). -/
theorem frozenElliptic_bounded
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hbound : HasWaveUpperTailBound p c U) :
    ∃ M : ℝ, ∀ x, |frozenElliptic p U x| ≤ M := by
  refine ⟨(MChi p) ^ p.γ, fun x => ?_⟩
  exact (Lemma_5_1_signal_bound_for_frozenElliptic p hU hbound x).1
/-- deriv frozenElliptic is bounded. -/
theorem frozenElliptic_deriv_bounded
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hbound : HasWaveUpperTailBound p c U) :
    ∃ M : ℝ, ∀ x, |deriv (frozenElliptic p U) x| ≤ M := by
  refine ⟨(MChi p) ^ p.γ, fun x => ?_⟩
  exact (Lemma_5_1_signal_bound_for_frozenElliptic p hU hbound x).2
/-- KEY APPLICATION: Under V's C² regularity (Differentiable + deriv V Differentiable)
+ V bounded + deriv V bounded + V satisfies the iteratedDeriv ODE + frozenElliptic
satisfies its ODE: V = frozenElliptic p U.

This uses bounded_solution_unique_of_iteratedDeriv_two_eq.
Currently this requires V C² as input — the regularity bootstrap from continuous to
C² is the missing piece (requires Picard-Lindelöf application). -/
theorem V_eq_frozenElliptic_strong
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hbound : HasWaveUpperTailBound p c U)
    (hU_cont : Continuous U)
    (hode_V : ∀ x, iteratedDeriv 2 V x - V x + (U x) ^ p.γ = 0)
    (hV_diff : Differentiable ℝ V)
    (hV_deriv_diff : Differentiable ℝ (deriv V))
    (hV_bdd : ∃ M : ℝ, ∀ x, |V x| ≤ M)
    (hV_deriv_bdd : ∃ M : ℝ, ∀ x, |deriv V x| ≤ M) :
    V = frozenElliptic p U := by
  have hU_bdd : IsCUnifBdd U := hbound.isCUnifBdd_of_continuous hU_cont
  have hU_nn : ∀ x, 0 ≤ U x := fun x => (hbound.pos x).le
  -- W = V - frozenElliptic
  set W : ℝ → ℝ := fun x => V x - frozenElliptic p U x with hW_def
  -- W is C² globally
  have hW_C2 : Differentiable ℝ W ∧ Differentiable ℝ (deriv W) :=
    W_C2_globally_of_V_C2_globally hV_diff hV_deriv_diff
      (frozenElliptic_differentiable p hU_bdd hU_nn)
      (fun x => frozenElliptic_deriv_differentiableAt p hU_bdd hU_nn x)
  -- W satisfies W'' = W
  have hW_ode : ∀ x, deriv (deriv W) x = W x := by
    intro x
    have hV_eq : deriv (deriv V) x = V x - (U x) ^ p.γ := by
      have h := hode_V x
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
      linarith
    have hFE_eq : deriv (deriv (frozenElliptic p U)) x =
        frozenElliptic p U x - (U x) ^ p.γ :=
      frozenElliptic_deriv_deriv_eq p hU_bdd hU_nn x
    have h_deriv_W_eq : deriv W = fun y => deriv V y - deriv (frozenElliptic p U) y := by
      funext y
      exact deriv_sub (hV_diff y) (frozenElliptic_differentiable p hU_bdd hU_nn y)
    have h_dd_W : deriv (deriv W) x = deriv (deriv V) x - deriv (deriv (frozenElliptic p U)) x := by
      rw [h_deriv_W_eq]
      exact deriv_sub (hV_deriv_diff x) (frozenElliptic_deriv_differentiableAt p hU_bdd hU_nn x)
    rw [h_dd_W, hV_eq, hFE_eq]
    change V x - (U x) ^ p.γ - (frozenElliptic p U x - (U x) ^ p.γ) = W x
    rw [hW_def]; ring
  -- W bounded
  have hW_bdd : ∃ M : ℝ, ∀ x, |W x| ≤ M := by
    obtain ⟨MV, hMV⟩ := hV_bdd
    have hFE := frozenElliptic_bounded p hU_bdd hbound
    obtain ⟨MFE, hMFE⟩ := hFE
    refine ⟨MV + MFE, fun x => ?_⟩
    have h1 : |W x| ≤ |V x| + |frozenElliptic p U x| := by
      rw [hW_def]; exact abs_sub _ _
    linarith [hMV x, hMFE x]
  -- deriv W bounded
  have hW_deriv_bdd : ∃ M : ℝ, ∀ x, |deriv W x| ≤ M := by
    obtain ⟨MV', hMV'⟩ := hV_deriv_bdd
    have hFE := frozenElliptic_deriv_bounded p hU_bdd hbound
    obtain ⟨MFE', hMFE'⟩ := hFE
    refine ⟨MV' + MFE', fun x => ?_⟩
    have h_deriv_W_eq : deriv W x = deriv V x - deriv (frozenElliptic p U) x :=
      deriv_sub (hV_diff x) (frozenElliptic_differentiable p hU_bdd hU_nn x)
    rw [h_deriv_W_eq]
    have h1 : |deriv V x - deriv (frozenElliptic p U) x| ≤
        |deriv V x| + |deriv (frozenElliptic p U) x| := abs_sub _ _
    linarith [hMV' x, hMFE' x]
  -- iteratedDeriv 2 W x = W x (using deriv (deriv W) form)
  have hW_iD2 : ∀ x, deriv (deriv W) x = W x := hW_ode
  -- Apply bounded_solution_unique
  have h_W_zero : ∀ x, W x = 0 :=
    bounded_solution_unique_of_iteratedDeriv_two_eq hW_C2.1 hW_C2.2 hW_iD2
      hW_bdd hW_deriv_bdd
  funext x
  have := h_W_zero x
  change V x = frozenElliptic p U x
  rw [hW_def] at this
  linarith
/-- TravelingWaveRegularity directly gives V bounded. -/
theorem V_bdd_of_TravelingWaveRegularity
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hreg : TravelingWaveRegularity p c U V) :
    ∃ M : ℝ, ∀ x, |V x| ≤ M :=
  ⟨(MChi p) ^ p.γ, fun x => (hreg.V_bound x).1⟩
/-- TravelingWaveRegularity directly gives deriv V bounded. -/
theorem V_deriv_bdd_of_TravelingWaveRegularity
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hreg : TravelingWaveRegularity p c U V) :
    ∃ M : ℝ, ∀ x, |deriv V x| ≤ M :=
  ⟨(MChi p) ^ p.γ, fun x => (hreg.V_bound x).2⟩
/-- Cleanest bridge IsTravelingWave + Regularity → V = frozenElliptic. -/
theorem IsTravelingWave.V_eq_frozenElliptic_full
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V) :
    V = frozenElliptic p U :=
  V_eq_frozenElliptic_strong hbound hreg.U_cont hTW.ode_V
    (fun x => hreg.V_diff x) (fun x => hreg.V_deriv_diff x)
    (V_bdd_of_TravelingWaveRegularity hreg)
    (V_deriv_bdd_of_TravelingWaveRegularity hreg)
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Filter Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
theorem frozenElliptic_deriv_comp_add_const
    (p : CMParams) {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hU0 : ∀ x, 0 ≤ U x) (a x : ℝ) :
    deriv (frozenElliptic p (fun y => U (y + a))) x =
      deriv (frozenElliptic p U) (x + a) := by
  rw [frozenElliptic_comp_add_const_fun p hU hU0 a]
  exact deriv_comp_add_const (frozenElliptic p U) a x
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped Topology Interval
open intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
/-- Arbitrary spatial translation version of the same heat-convolution
identity. -/
theorem wholeLineCauchyHeatOp_eval_shift_eq_input_shift
    (t d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    wholeLineCauchyHeatOp t f (x + d) =
      wholeLineCauchyHeatOp t (fun y => f (y + d)) x := by
  unfold wholeLineCauchyHeatOp modifiedSemigroup heatSemigroup
  congr 1
  let g : ℝ → ℝ := fun y => heatKernel t (x + d - y) * f y
  have hshift := integral_add_right_eq_self (μ := volume) g d
  rw [show (∫ y : ℝ, heatKernel t (x + d - y) * f y) =
      ∫ y : ℝ, g y by rfl]
  rw [← hshift]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  dsimp [g]
  congr 2
  ring
/-- Arbitrary spatial translation also commutes with the kernel-gradient
operator. -/
theorem wholeLineCauchyHeatGradOp_eval_shift_eq_input_shift
    (t d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    wholeLineCauchyHeatGradOp t f (x + d) =
      wholeLineCauchyHeatGradOp t (fun y => f (y + d)) x := by
  unfold wholeLineCauchyHeatGradOp
  let g : ℝ → ℝ := fun y => Real.exp (-t) *
    (deriv (fun z : ℝ => heatKernel t (z - y)) (x + d) * f y)
  have hshift := integral_add_right_eq_self (μ := volume) g d
  rw [show (∫ y : ℝ, Real.exp (-t) *
      (deriv (fun z : ℝ => heatKernel t (z - y)) (x + d) * f y)) =
      ∫ y : ℝ, g y by rfl]
  rw [← hshift]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  dsimp [g]
  rw [deriv_heatKernel_translated_left_global,
    deriv_heatKernel_translated_left_global]
  congr 2
  ring_nf
/-- Measurability in the positive lag variable for the moving heat flow. -/
theorem wholeLineCauchyMovingHeatOp_aestronglyMeasurable
    {c x : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    AEStronglyMeasurable
      (fun t : ℝ => wholeLineCauchyMovingHeatOp c t f x) volume := by
  let J : ℝ × ℝ → ℝ := fun q =>
    Real.exp (-q.1) * heatKernel q.1 (x + c * q.1 - q.2) * f q.2
  have hJ : AEStronglyMeasurable J (volume.prod volume) := by
    have hker : AEStronglyMeasurable
        (fun q : ℝ × ℝ => heatKernel q.1 (x + c * q.1 - q.2))
        (volume.prod volume) := by
      unfold heatKernel
      fun_prop
    exact ((Real.continuous_exp.comp
      (continuous_fst.neg)).aestronglyMeasurable.mul hker) |>.mul
        (hf.comp continuous_snd).aestronglyMeasurable
  have hint : AEStronglyMeasurable
      (fun t : ℝ => ∫ y : ℝ, J (t, y)) volume :=
    AEStronglyMeasurable.integral_prod_right'
      (μ := volume) (ν := volume) (f := J) hJ
  have heq : (fun t : ℝ => wholeLineCauchyMovingHeatOp c t f x) =
      fun t => ∫ y : ℝ, J (t, y) := by
    funext t
    unfold wholeLineCauchyMovingHeatOp wholeLineCauchyHeatOp
      modifiedSemigroup heatSemigroup
    dsimp [J]
    rw [show (fun y : ℝ => Real.exp (-t) *
        heatKernel t (x + c * t - y) * f y) =
      fun y => Real.exp (-t) *
        (heatKernel t (x + c * t - y) * f y) by
          funext y
          ring]
    rw [MeasureTheory.integral_const_mul]
  rw [heq]
  exact hint
/-- A bounded continuous source has an interval-integrable moving heat
history on every finite positive lag interval. -/
theorem wholeLineCauchyMovingHeatOp_intervalIntegrable
    {c t x M : ℝ} {f : ℝ → ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (hf : Continuous f) (hfb : ∀ y, |f y| ≤ M) :
    IntervalIntegrable
      (fun r : ℝ => wholeLineCauchyMovingHeatOp c r f x) volume 0 t := by
  apply intervalIntegrable_of_aestronglyMeasurable_of_norm_le ht.le
    (wholeLineCauchyMovingHeatOp_aestronglyMeasurable hf)
  · intro r hr
    rw [Real.norm_eq_abs]
    exact wholeLineCauchyHeatOp_abs_bound_of_nonneg_time hfb hM
      hf.aestronglyMeasurable hr.1 (x + c * r)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- Scalar heat convolution preserves pointwise differences of BUC inputs.
This is stated at the scalar operator level to avoid the duplicate additive
instances carried by the reducible BUC submodule abbreviation. -/
theorem wholeLineCauchyHeatOp_sub_buc
    {t : ℝ} (ht : 0 < t) (u₂ u₁ : WholeLineBUC) (x : ℝ) :
    wholeLineCauchyHeatOp t (fun y => u₂.1 y - u₁.1 y) x =
      wholeLineCauchyHeatOp t u₂.1 x -
        wholeLineCauchyHeatOp t u₁.1 x := by
  let D : WholeLineBUC := ⟨u₂.1 - u₁.1, u₂.2.sub u₁.2⟩
  have hconv := kernelConvVal_sub
    (wholeLineModifiedHeatKernel_continuous ht)
    (wholeLineModifiedHeatKernel_integrable ht) u₂.1 u₁.1 x
  have hD := kernelConvVal_wholeLineModifiedHeatKernel_eq ht D x
  have h₂ := kernelConvVal_wholeLineModifiedHeatKernel_eq ht u₂ x
  have h₁ := kernelConvVal_wholeLineModifiedHeatKernel_eq ht u₁ x
  rw [hD, h₂, h₁] at hconv
  exact hconv
/-- Scalar heat-gradient convolution preserves pointwise differences of BUC
inputs. -/
theorem wholeLineCauchyHeatGradOp_sub_buc
    {t : ℝ} (ht : 0 < t) (u₂ u₁ : WholeLineBUC) (x : ℝ) :
    wholeLineCauchyHeatGradOp t (fun y => u₂.1 y - u₁.1 y) x =
      wholeLineCauchyHeatGradOp t u₂.1 x -
        wholeLineCauchyHeatGradOp t u₁.1 x := by
  let D : WholeLineBUC := ⟨u₂.1 - u₁.1, u₂.2.sub u₁.2⟩
  have hconv := kernelConvVal_sub
    (wholeLineModifiedHeatGradientKernel_continuous ht)
    (wholeLineModifiedHeatGradientKernel_integrable ht) u₂.1 u₁.1 x
  have hD := kernelConvVal_wholeLineModifiedHeatGradientKernel_eq ht D x
  have h₂ := kernelConvVal_wholeLineModifiedHeatGradientKernel_eq ht u₂ x
  have h₁ := kernelConvVal_wholeLineModifiedHeatGradientKernel_eq ht u₁ x
  rw [hD, h₂, h₁] at hconv
  exact hconv
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The moving-frame heat operator commutes with a spatial translation. -/
theorem movingFrameHeatOp_eval_shift_eq_input_shift
    (c t d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    movingFrameHeatOp c t f (x + d) =
      movingFrameHeatOp c t (fun y => f (y + d)) x := by
  unfold movingFrameHeatOp
  rw [show x + d + c * t = (x + c * t) + d by ring]
  exact wholeLineCauchyHeatOp_eval_shift_eq_input_shift
    t d f (x + c * t)
/-- The moving-frame heat-gradient operator commutes with the same spatial
translation. -/
theorem movingFrameHeatGradOp_eval_shift_eq_input_shift
    (c t d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    movingFrameHeatGradOp c t f (x + d) =
      movingFrameHeatGradOp c t (fun y => f (y + d)) x := by
  unfold movingFrameHeatGradOp
  rw [show x + d + c * t = (x + c * t) + d by ring]
  exact wholeLineCauchyHeatGradOp_eval_shift_eq_input_shift
    t d f (x + c * t)
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
theorem spatialDifferenceQuotient_movingFrameHeatOp_buc
    {t : ℝ} (ht : 0 < t) (c h : ℝ) (u : WholeLineBUC) (x : ℝ) :
    spatialDifferenceQuotient h
        (movingFrameHeatOp c t u.1) x =
      movingFrameHeatOp c t
        (wholeLineBUCSpatialDifferenceQuotientCLM h u).1 x := by
  have hlin :
      wholeLineCauchyHeatBUC t ht
          (wholeLineBUCSpatialDifferenceQuotientCLM h u) =
        h⁻¹ • (wholeLineCauchyHeatBUC t ht
            (wholeLineBUCTranslate h u) -
          wholeLineCauchyHeatBUC t ht u) := by
    rw [← wholeLineCauchyHeatBUCCLM_apply,
      ← wholeLineCauchyHeatBUCCLM_apply,
      ← wholeLineCauchyHeatBUCCLM_apply]
    change wholeLineCauchyHeatBUCCLM t ht
        (h⁻¹ • (wholeLineBUCTranslate h u - u)) = _
    rw [map_smul]
    exact congrArg (fun z : WholeLineBUC => h⁻¹ • z)
      (map_sub (wholeLineCauchyHeatBUCCLM t ht)
        (wholeLineBUCTranslate h u) u)
  have hlinval :
      wholeLineCauchyHeatOp t
          (wholeLineBUCSpatialDifferenceQuotientCLM h u).1
          (x + c * t) =
        h⁻¹ * (wholeLineCauchyHeatOp t
            (wholeLineBUCTranslate h u).1 (x + c * t) -
          wholeLineCauchyHeatOp t u.1 (x + c * t)) := by
    simpa only [wholeLineCauchyHeatBUC_apply,
      Submodule.coe_smul, Submodule.coe_sub,
      BoundedContinuousFunction.coe_smul,
      BoundedContinuousFunction.coe_sub,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using
      congrArg (fun w : WholeLineBUC => w.1 (x + c * t)) hlin
  change spatialDifferenceQuotient h
      (movingFrameHeatOp c t u.1) x = _
  rw [spatialDifferenceQuotient,
    movingFrameHeatOp_eval_shift_eq_input_shift]
  change
    (wholeLineCauchyHeatOp t (wholeLineBUCTranslate h u).1
          (x + c * t) -
        wholeLineCauchyHeatOp t u.1 (x + c * t)) / h = _
  rw [div_eq_mul_inv]
  simpa [movingFrameHeatOp, mul_comm] using hlinval.symm
theorem spatialDifferenceQuotient_movingFrameHeatGradOp_buc
    {t : ℝ} (ht : 0 < t) (c h : ℝ) (u : WholeLineBUC) (x : ℝ) :
    spatialDifferenceQuotient h
        (movingFrameHeatGradOp c t u.1) x =
      movingFrameHeatGradOp c t
        (wholeLineBUCSpatialDifferenceQuotientCLM h u).1 x := by
  have hlin :
      wholeLineCauchyHeatGradientBUC t ht
          (wholeLineBUCSpatialDifferenceQuotientCLM h u) =
        h⁻¹ • (wholeLineCauchyHeatGradientBUC t ht
            (wholeLineBUCTranslate h u) -
          wholeLineCauchyHeatGradientBUC t ht u) := by
    rw [← wholeLineCauchyHeatGradientBUCCLM_apply,
      ← wholeLineCauchyHeatGradientBUCCLM_apply,
      ← wholeLineCauchyHeatGradientBUCCLM_apply]
    change wholeLineCauchyHeatGradientBUCCLM t ht
        (h⁻¹ • (wholeLineBUCTranslate h u - u)) = _
    rw [map_smul]
    exact congrArg (fun z : WholeLineBUC => h⁻¹ • z)
      (map_sub (wholeLineCauchyHeatGradientBUCCLM t ht)
        (wholeLineBUCTranslate h u) u)
  have hlinval :
      wholeLineCauchyHeatGradOp t
          (wholeLineBUCSpatialDifferenceQuotientCLM h u).1
          (x + c * t) =
        h⁻¹ * (wholeLineCauchyHeatGradOp t
            (wholeLineBUCTranslate h u).1 (x + c * t) -
          wholeLineCauchyHeatGradOp t u.1 (x + c * t)) := by
    simpa only [wholeLineCauchyHeatGradientBUC_apply,
      Submodule.coe_smul, Submodule.coe_sub,
      BoundedContinuousFunction.coe_smul,
      BoundedContinuousFunction.coe_sub,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using
      congrArg (fun w : WholeLineBUC => w.1 (x + c * t)) hlin
  change spatialDifferenceQuotient h
      (movingFrameHeatGradOp c t u.1) x = _
  rw [spatialDifferenceQuotient,
    movingFrameHeatGradOp_eval_shift_eq_input_shift]
  change
    (wholeLineCauchyHeatGradOp t (wholeLineBUCTranslate h u).1
          (x + c * t) -
        wholeLineCauchyHeatGradOp t u.1 (x + c * t)) / h = _
  rw [div_eq_mul_inv]
  simpa [movingFrameHeatGradOp, mul_comm] using hlinval.symm
theorem spatialDifferenceQuotient_movingFrameHeatOp
    {t : ℝ} (ht : 0 < t) (c h : ℝ) (u : WholeLineBUC) (x : ℝ) :
    spatialDifferenceQuotient h
        (movingFrameHeatOp c t u.1) x =
      movingFrameHeatOp c t
        (spatialDifferenceQuotient h u.1) x := by
  simpa only [wholeLineBUCSpatialDifferenceQuotientCLM_coe] using
    spatialDifferenceQuotient_movingFrameHeatOp_buc
      ht c h u x
theorem spatialDifferenceQuotient_movingFrameHeatGradOp
    {t : ℝ} (ht : 0 < t) (c h : ℝ) (u : WholeLineBUC) (x : ℝ) :
    spatialDifferenceQuotient h
        (movingFrameHeatGradOp c t u.1) x =
      movingFrameHeatGradOp c t
        (spatialDifferenceQuotient h u.1) x := by
  simpa only [wholeLineBUCSpatialDifferenceQuotientCLM_coe] using
    spatialDifferenceQuotient_movingFrameHeatGradOp_buc
      ht c h u x
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineBUC_intervalIntegrable_eval
    {a b : ℝ} {F : ℝ → WholeLineBUC}
    (hF : IntervalIntegrable F volume a b) (x : ℝ) :
    IntervalIntegrable (fun s => (F s).1 x) volume a b := by
  constructor
  · have hFi : Integrable F (volume.restrict (Set.Ioc a b)) := hF.1
    exact hFi.norm.mono'
      ((wholeLineBUCEvalCLM x).continuous.comp_aestronglyMeasurable
        hFi.aestronglyMeasurable)
      (Eventually.of_forall fun s => by
        simpa only [Real.norm_eq_abs] using
          WholeLineBUC.abs_apply_le_norm (F s) x)
  · have hFi : Integrable F (volume.restrict (Set.Ioc b a)) := hF.2
    exact hFi.norm.mono'
      ((wholeLineBUCEvalCLM x).continuous.comp_aestronglyMeasurable
        hFi.aestronglyMeasurable)
      (Eventually.of_forall fun s => by
        simpa only [Real.norm_eq_abs] using
          WholeLineBUC.abs_apply_le_norm (F s) x)
theorem wholeLineCauchyFluxSourceTrajectory_eq_physical_of_strip
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (U z).1 x ∈ Set.Icc (0 : ℝ) M)
    (s : ℝ) :
    (wholeLineCauchyFluxSourceTrajectory p hM hT U s).1 =
      wholeLineChemotaxisFlux p
        (wholeLineBUCTrajectoryExtend hT U s).1 := by
  change wholeLineCauchyTruncatedFlux p M
      (wholeLineBUCTrajectoryExtend hT U s).1 = _
  apply wholeLineCauchyTruncatedFlux_eq_of_mem_Icc p hM
  intro x
  exact hstrip (Set.projIcc 0 T hT s) x
theorem wholeLineCauchyReactionSourceTrajectory_eq_physical_of_strip
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (U z).1 x ∈ Set.Icc (0 : ℝ) M)
    (s : ℝ) :
    (wholeLineCauchyReactionSourceTrajectory p hM hT U s).1 =
      wholeLineCauchyShiftedReaction p
        (wholeLineBUCTrajectoryExtend hT U s).1 := by
  change wholeLineCauchyTruncatedReaction p M
      (wholeLineBUCTrajectoryExtend hT U s).1 = _
  apply wholeLineCauchyTruncatedReaction_eq_of_mem_Icc p hM
  intro x
  exact hstrip (Set.projIcc 0 T hT s) x
theorem wholeLineCauchyCoMovingFluxSource_eq_physical_of_strip
    (p : CMParams) (c : ℝ) {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (U : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (U z).1 x ∈ Set.Icc (0 : ℝ) M) (s : ℝ) :
    wholeLineCauchyCoMovingFluxSource p c hM hT U s =
      fun x => wholeLineChemotaxisFlux p
        (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s) := by
  funext x
  unfold wholeLineCauchyCoMovingFluxSource
  rw [wholeLineCauchyFluxSourceTrajectory_eq_physical_of_strip
    p hM hT U hstrip s]
theorem wholeLineCauchyCoMovingReactionSource_eq_physical_of_strip
    (p : CMParams) (c : ℝ) {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (U : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (U z).1 x ∈ Set.Icc (0 : ℝ) M) (s : ℝ) :
    wholeLineCauchyCoMovingReactionSource p c hM hT U s =
      fun x => wholeLineCauchyShiftedReaction p
        (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s) := by
  funext x
  unfold wholeLineCauchyCoMovingReactionSource
  rw [wholeLineCauchyReactionSourceTrajectory_eq_physical_of_strip
    p hM hT U hstrip s]
theorem wholeLineCauchyCoMovingGradientIntegrand_intervalIntegrable
    (p : CMParams) {M T a t c : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ha : 0 ≤ a) (hat : a ≤ t)
    (U : WholeLineBUCTrajectory T) (x : ℝ) :
    IntervalIntegrable (fun s =>
      movingFrameHeatGradOp c (t - s)
        (wholeLineCauchyCoMovingFluxSource p c hM hT U s) x)
      volume a t := by
  have ht : 0 ≤ t := ha.trans hat
  have hfull := wholeLineCauchyGradientBUCIntegrand_intervalIntegrable
    p hM hT U ht
  have hbase : IntervalIntegrable
      (wholeLineCauchyGradientBUCIntegrand p hM hT U t)
      volume a t := by
    apply hfull.mono_set
    rw [Set.uIcc_of_le hat, Set.uIcc_of_le ht]
    exact Set.Icc_subset_Icc_left ha
  let X : ℝ := x + c * t
  have heval := wholeLineBUC_intervalIntegrable_eval hbase X
  apply heval.congr_ae
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (Measure.ae_ne volume t)] with s hs hne
  rw [Set.uIoc_of_le hat] at hs
  have hlag : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
  unfold wholeLineCauchyGradientBUCIntegrand
  have htotal : wholeLineCauchyHeatGradientBUCTotal (t - s)
        (wholeLineCauchyFluxSourceTrajectory p hM hT U s) =
      wholeLineCauchyHeatGradientBUC (t - s) hlag
        (wholeLineCauchyFluxSourceTrajectory p hM hT U s) := by
    simp [wholeLineCauchyHeatGradientBUCTotal, hlag]
  rw [htotal, wholeLineCauchyHeatGradientBUC_apply]
  unfold movingFrameHeatGradOp wholeLineCauchyCoMovingFluxSource
  rw [show X = (x + c * (t - s)) + c * s by dsimp [X]; ring]
  exact wholeLineCauchyHeatGradOp_eval_shift_eq_input_shift
    (t - s) (c * s)
      (wholeLineCauchyFluxSourceTrajectory p hM hT U s).1
      (x + c * (t - s))
theorem wholeLineCauchyCoMovingValueIntegrand_intervalIntegrable
    (p : CMParams) {M T a t c : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ha : 0 ≤ a) (hat : a ≤ t)
    (U : WholeLineBUCTrajectory T) (x : ℝ) :
    IntervalIntegrable (fun s =>
      movingFrameHeatOp c (t - s)
        (wholeLineCauchyCoMovingReactionSource p c hM hT U s) x)
      volume a t := by
  have ht : 0 ≤ t := ha.trans hat
  have hfull := wholeLineCauchyValueBUCIntegrand_intervalIntegrable
    p hM hT U ht
  have hbase : IntervalIntegrable
      (wholeLineCauchyValueBUCIntegrand p hM hT U t)
      volume a t := by
    apply hfull.mono_set
    rw [Set.uIcc_of_le hat, Set.uIcc_of_le ht]
    exact Set.Icc_subset_Icc_left ha
  let X : ℝ := x + c * t
  have heval := wholeLineBUC_intervalIntegrable_eval hbase X
  apply heval.congr_ae
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (Measure.ae_ne volume t)] with s hs hne
  rw [Set.uIoc_of_le hat] at hs
  have hlag : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
  unfold wholeLineCauchyValueBUCIntegrand
  have htotal : wholeLineCauchyHeatBUCTotal (t - s)
        (wholeLineCauchyReactionSourceTrajectory p hM hT U s) =
      wholeLineCauchyHeatBUC (t - s) hlag
        (wholeLineCauchyReactionSourceTrajectory p hM hT U s) := by
    simp [wholeLineCauchyHeatBUCTotal, hlag]
  rw [htotal, wholeLineCauchyHeatBUC_apply]
  unfold movingFrameHeatOp wholeLineCauchyCoMovingReactionSource
  rw [show X = (x + c * (t - s)) + c * s by dsimp [X]; ring]
  exact wholeLineCauchyHeatOp_eval_shift_eq_input_shift
    (t - s) (c * s)
      (wholeLineCauchyReactionSourceTrajectory p hM hT U s).1
      (x + c * (t - s))
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- The conjugated raw quotient commutes with the moving value heat flow. -/
theorem rawSpatialDifferenceQuotient_movingFrameHeatOp_buc
    {t : ℝ} (ht : 0 < t) (c h eta : ℝ)
    (u : WholeLineBUC) (x : ℝ) :
    eta * movingFrameHeatOp c t u.1 x +
        spatialDifferenceQuotient h
          (movingFrameHeatOp c t u.1) x =
      movingFrameHeatOp c t
        (fun y => eta * u.1 y + spatialDifferenceQuotient h u.1 y) x := by
  rw [spatialDifferenceQuotient_movingFrameHeatOp ht c h u x]
  let q : WholeLineBUC := wholeLineBUCSpatialDifferenceQuotientCLM h u
  have hlin : wholeLineCauchyHeatBUC t ht (eta • u + q) =
      eta • wholeLineCauchyHeatBUC t ht u +
        wholeLineCauchyHeatBUC t ht q := by
    rw [← wholeLineCauchyHeatBUCCLM_apply,
      ← wholeLineCauchyHeatBUCCLM_apply,
      ← wholeLineCauchyHeatBUCCLM_apply]
    exact (wholeLineCauchyHeatBUCCLM t ht).map_add (eta • u) q |>.trans
      (congrArg (fun z => z + wholeLineCauchyHeatBUCCLM t ht q)
        ((wholeLineCauchyHeatBUCCLM t ht).map_smul eta u))
  have hpoint := congrArg
    (fun w : WholeLineBUC => w.1 (x + c * t)) hlin
  have hq : q.1 = spatialDifferenceQuotient h u.1 := by
    exact wholeLineBUCSpatialDifferenceQuotientCLM_coe h u
  change eta * wholeLineCauchyHeatOp t u.1 (x + c * t) +
      wholeLineCauchyHeatOp t (spatialDifferenceQuotient h u.1)
        (x + c * t) = _
  have hsimpa := hpoint.symm; simp only [movingFrameHeatOp, wholeLineCauchyHeatBUC_apply,
    Submodule.coe_add, Submodule.coe_smul,
    BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_smul,
    Pi.add_apply, smul_eq_mul, q, hq] at hsimpa ⊢; exact hsimpa
/-- The conjugated raw quotient commutes with the moving heat-gradient
flow. -/
theorem rawSpatialDifferenceQuotient_movingFrameHeatGradOp_buc
    {t : ℝ} (ht : 0 < t) (c h eta : ℝ)
    (u : WholeLineBUC) (x : ℝ) :
    eta * movingFrameHeatGradOp c t u.1 x +
        spatialDifferenceQuotient h
          (movingFrameHeatGradOp c t u.1) x =
      movingFrameHeatGradOp c t
        (fun y => eta * u.1 y + spatialDifferenceQuotient h u.1 y) x := by
  rw [spatialDifferenceQuotient_movingFrameHeatGradOp ht c h u x]
  let q : WholeLineBUC := wholeLineBUCSpatialDifferenceQuotientCLM h u
  have hlin : wholeLineCauchyHeatGradientBUC t ht (eta • u + q) =
      eta • wholeLineCauchyHeatGradientBUC t ht u +
        wholeLineCauchyHeatGradientBUC t ht q := by
    rw [← wholeLineCauchyHeatGradientBUCCLM_apply,
      ← wholeLineCauchyHeatGradientBUCCLM_apply,
      ← wholeLineCauchyHeatGradientBUCCLM_apply]
    exact (wholeLineCauchyHeatGradientBUCCLM t ht).map_add (eta • u) q |>.trans
      (congrArg (fun z => z + wholeLineCauchyHeatGradientBUCCLM t ht q)
        ((wholeLineCauchyHeatGradientBUCCLM t ht).map_smul eta u))
  have hpoint := congrArg
    (fun w : WholeLineBUC => w.1 (x + c * t)) hlin
  have hq : q.1 = spatialDifferenceQuotient h u.1 := by
    exact wholeLineBUCSpatialDifferenceQuotientCLM_coe h u
  change eta * wholeLineCauchyHeatGradOp t u.1 (x + c * t) +
      wholeLineCauchyHeatGradOp t (spatialDifferenceQuotient h u.1)
        (x + c * t) = _
  have hsimpa := hpoint.symm; simp only [movingFrameHeatGradOp,
    wholeLineCauchyHeatGradientBUC_apply,
    Submodule.coe_add, Submodule.coe_smul,
    BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_smul,
    Pi.add_apply, smul_eq_mul, q, hq] at hsimpa ⊢; exact hsimpa
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- Value moving heat flow commutes with the raw quotient, in the named raw
interface. -/
theorem rawSpatialDifferenceQuotient_movingFrameHeatOp
    {t : ℝ} (ht : 0 < t) (c h eta : ℝ)
    (u : WholeLineBUC) (x : ℝ) :
    rawSpatialDifferenceQuotient eta h
        (movingFrameHeatOp c t u.1) x =
      movingFrameHeatOp c t
        (rawSpatialDifferenceQuotient eta h u.1) x := by
  exact rawSpatialDifferenceQuotient_movingFrameHeatOp_buc
    ht c h eta u x
/-- Gradient moving heat flow commutes with the raw quotient. -/
theorem rawSpatialDifferenceQuotient_movingFrameHeatGradOp
    {t : ℝ} (ht : 0 < t) (c h eta : ℝ)
    (u : WholeLineBUC) (x : ℝ) :
    rawSpatialDifferenceQuotient eta h
        (movingFrameHeatGradOp c t u.1) x =
      movingFrameHeatGradOp c t
        (rawSpatialDifferenceQuotient eta h u.1) x := by
  exact rawSpatialDifferenceQuotient_movingFrameHeatGradOp_buc
    ht c h eta u x
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Translation covariance of the genuine chemotaxis flux. -/
theorem wholeLineChemotaxisFlux_comp_add_const
    (p : CMParams) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu0 : ∀ x, 0 ≤ u x) (a y : ℝ) :
    wholeLineChemotaxisFlux p (fun x => u (x + a)) y =
      wholeLineChemotaxisFlux p u (y + a) := by
  unfold wholeLineChemotaxisFlux
  rw [frozenElliptic_deriv_comp_add_const p hu hu0 a y]
/-- Translation covariance of the shifted logistic reaction. -/
theorem wholeLineCauchyShiftedReaction_comp_add_const
    (p : CMParams) (u : ℝ → ℝ) (a y : ℝ) :
    wholeLineCauchyShiftedReaction p (fun x => u (x + a)) y =
      wholeLineCauchyShiftedReaction p u (y + a) := by
  rfl
/-- On the physical strip, the canonical co-moving flux source is exactly
the genuine flux of the co-moving population slice. -/
theorem wholeLineCauchyCoMovingFluxSource_eq_genuineFlux_of_strip
    (p : CMParams) (c : ℝ) {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (U : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (U z).1 x ∈ Set.Icc (0 : ℝ) M) (s : ℝ) :
    wholeLineCauchyCoMovingFluxSource p c hM hT U s =
      wholeLineChemotaxisFlux p (fun x =>
        (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s)) := by
  rw [wholeLineCauchyCoMovingFluxSource_eq_physical_of_strip
    p c hM hT U hstrip s]
  funext x
  symm
  apply wholeLineChemotaxisFlux_comp_add_const
  · exact WholeLineBUC.isCUnifBdd
      (wholeLineBUCTrajectoryExtend hT U s)
  · intro y
    change 0 ≤ (U (Set.projIcc 0 T hT s)).1 y
    exact (hstrip (Set.projIcc 0 T hT s) y).1
/-- On the physical strip, the canonical co-moving reaction source is
exactly the shifted reaction of the co-moving population slice. -/
theorem wholeLineCauchyCoMovingReactionSource_eq_genuineReaction_of_strip
    (p : CMParams) (c : ℝ) {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (U : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (U z).1 x ∈ Set.Icc (0 : ℝ) M) (s : ℝ) :
    wholeLineCauchyCoMovingReactionSource p c hM hT U s =
      wholeLineCauchyShiftedReaction p (fun x =>
        (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s)) := by
  rw [wholeLineCauchyCoMovingReactionSource_eq_physical_of_strip
    p c hM hT U hstrip s]
  funext x
  symm
  exact wholeLineCauchyShiftedReaction_comp_add_const p
    (wholeLineBUCTrajectoryExtend hT U s).1 (c * s) x
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- Moving heat flow preserves differences of BUC inputs. -/
theorem movingFrameHeatOp_sub_buc
    {q : ℝ} (hq : 0 < q) (c : ℝ)
    (u v : WholeLineBUC) (x : ℝ) :
    movingFrameHeatOp c q (fun y => u.1 y - v.1 y) x =
      movingFrameHeatOp c q u.1 x -
        movingFrameHeatOp c q v.1 x := by
  simpa only [movingFrameHeatOp] using
    wholeLineCauchyHeatOp_sub_buc hq u v (x + c * q)
/-- Moving heat-gradient flow preserves differences of BUC inputs. -/
theorem movingFrameHeatGradOp_sub_buc
    {q : ℝ} (hq : 0 < q) (c : ℝ)
    (u v : WholeLineBUC) (x : ℝ) :
    movingFrameHeatGradOp c q (fun y => u.1 y - v.1 y) x =
      movingFrameHeatGradOp c q u.1 x -
        movingFrameHeatGradOp c q v.1 x := by
  simpa only [movingFrameHeatGradOp] using
    wholeLineCauchyHeatGradOp_sub_buc hq u v (x + c * q)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
theorem IsTravelingWave.wholeLineTravelingWaveFlux_eq_chemotaxisFlux
    (p : CMParams) {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V) :
    wholeLineTravelingWaveFlux p U V = wholeLineChemotaxisFlux p U := by
  have hVEq : V = frozenElliptic p U :=
    IsTravelingWave.V_eq_frozenElliptic_full hTW hbound hreg
  rw [hVEq]
  rfl
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
theorem movingFrameHeatOp_raw_eq_eta_add_spatialDQ_buc
    {q : ℝ} (hq : 0 < q) (eta c d : ℝ)
    (u : WholeLineBUC) (x : ℝ) :
    movingFrameHeatOp c q
        (rawSpatialDifferenceQuotient eta d u.1) x =
      eta * movingFrameHeatOp c q u.1 x +
        movingFrameHeatOp c q
          (spatialDifferenceQuotient d u.1) x := by
  have hraw := rawSpatialDifferenceQuotient_movingFrameHeatOp
    hq c d eta u x
  have hdq := spatialDifferenceQuotient_movingFrameHeatOp
    hq c d u x
  unfold rawSpatialDifferenceQuotient at hraw
  rw [hdq] at hraw
  exact hraw.symm
theorem movingFrameHeatGradOp_raw_eq_eta_add_spatialDQ_buc
    {q : ℝ} (hq : 0 < q) (eta c d : ℝ)
    (u : WholeLineBUC) (x : ℝ) :
    movingFrameHeatGradOp c q
        (rawSpatialDifferenceQuotient eta d u.1) x =
      eta * movingFrameHeatGradOp c q u.1 x +
        movingFrameHeatGradOp c q
          (spatialDifferenceQuotient d u.1) x := by
  have hraw := rawSpatialDifferenceQuotient_movingFrameHeatGradOp
    hq c d eta u x
  have hdq := spatialDifferenceQuotient_movingFrameHeatGradOp
    hq c d u x
  unfold rawSpatialDifferenceQuotient at hraw
  rw [hdq] at hraw
  exact hraw.symm
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval NNReal
open Chemotaxis

theorem solution
    (p : CMParams) {M T a q eta c d x D E F FD R : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (ha : 0 < a) (hq : 0 < q) (haq : a + q ≤ T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ y,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 y ∈
        Set.Icc (0 : ℝ) M)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hR : 0 ≤ R)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p Uw Vw y| ≤ F)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p Uw Vw) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p Uw Vw)
      (deriv (wholeLineTravelingWaveFlux p Uw Vw) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p Uw Vw)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p Uw y| ≤ R)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p Uw))
    (hgrad_int_x : IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 q)
    (hgrad_int_xd : IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p Uw Vw) (x + d)) volume 0 q) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let za : Set.Icc (0 : ℝ) T :=
      ⟨a, ha.le, (le_add_of_nonneg_right hq.le).trans haq⟩
    let zaq : Set.Icc (0 : ℝ) T :=
      ⟨a + q, (add_pos ha hq).le, haq⟩
    let us : ℝ → ℝ → ℝ := fun s y =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s)
    rawSpatialDifferenceQuotient eta d
        (fun y => (Traj zaq).1 (y + c * (a + q)) - Uw y) x =
      movingFrameHeatOp c q
        (rawSpatialDifferenceQuotient eta d
          (fun y => (Traj za).1 (y + c * a) - Uw y)) x +
      (-p.χ) * (∫ s in a..(a + q),
        movingFrameHeatGradOp c (a + q - s)
          (rawSpatialDifferenceQuotient eta d (fun y =>
            wholeLineChemotaxisFlux p (us s) y -
              wholeLineChemotaxisFlux p Uw y)) x) +
      ∫ s in a..(a + q),
        movingFrameHeatOp c (a + q - s)
          (rawSpatialDifferenceQuotient eta d (fun y =>
            wholeLineCauchyShiftedReaction p (us s) y -
              wholeLineCauchyShiftedReaction p Uw y)) x := by
  dsimp only
  let Traj : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let za : Set.Icc (0 : ℝ) T :=
    ⟨a, ha.le, (le_add_of_nonneg_right hq.le).trans haq⟩
  let zaq : Set.Icc (0 : ℝ) T :=
    ⟨a + q, (add_pos ha hq).le, haq⟩
  let us : ℝ → ℝ → ℝ := fun s y =>
    (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s)
  let W₀ : ℝ → ℝ := fun y => (Traj za).1 (y + c * a) - Uw y
  let W₁ : ℝ → ℝ := fun y => (Traj zaq).1 (y + c * (a + q)) - Uw y
  let Fw : ℝ → ℝ := wholeLineChemotaxisFlux p Uw
  let Rw : ℝ → ℝ := wholeLineCauchyShiftedReaction p Uw
  let Fc : ℝ → ℝ → ℝ := fun s => wholeLineChemotaxisFlux p (us s)
  let Rc : ℝ → ℝ → ℝ := fun s => wholeLineCauchyShiftedReaction p (us s)
  let G : ℝ → ℝ → ℝ := fun s y => Fc s y - Fw y
  let Q : ℝ → ℝ → ℝ := fun s y => Rc s y - Rw y
  let HV : ℝ := movingFrameHeatOp c q W₀ x
  let HD : ℝ := movingFrameHeatOp c q
    (spatialDifferenceQuotient d W₀) x
  let GV : ℝ → ℝ := fun s => movingFrameHeatGradOp c (a + q - s)
    (G s) x
  let GD : ℝ → ℝ := fun s => movingFrameHeatGradOp c (a + q - s)
    (spatialDifferenceQuotient d (G s)) x
  let RV : ℝ → ℝ := fun s => movingFrameHeatOp c (a + q - s)
    (Q s) x
  let RD : ℝ → ℝ := fun s => movingFrameHeatOp c (a + q - s)
    (spatialDifferenceQuotient d (Q s)) x
  have hval :=
    wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_restart_identity
      p hM hT u₀ hsmall ha hq haq hstrip hTW hbound hreg
      hD hFD hR hUd hUdd hUddcont hflux hfluxd hflux_has
      hfluxd_cont hreact hreact_cont hgrad_int_x (x := x)
  dsimp only at hval
  change W₁ x = HV + (-p.χ) * (∫ s in a..(a + q), GV s) +
    ∫ s in a..(a + q), RV s at hval
  have hdq :=
    wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_restart_spatialDQ_identity
      p hM hT u₀ hsmall ha hq haq hstrip hTW hbound hreg
      hD hFD hR hUd hUdd hUddcont hflux hfluxd hflux_has
      hfluxd_cont hreact hreact_cont hgrad_int_x hgrad_int_xd
      (c := c) (d := d) (x := x)
  dsimp only at hdq
  change spatialDifferenceQuotient d W₁ x =
    HD + (-p.χ) * (∫ s in a..(a + q), GD s) +
      ∫ s in a..(a + q), RD s at hdq
  let UaBUC : WholeLineBUC := wholeLineBUCTranslate (c * a) (Traj za)
  have hUwBound : ∀ y, |Uw y| ≤ MChi p := by
    intro y
    rw [abs_of_pos (hbound.pos y)]
    exact hbound.le_MChi y
  let UwBUC : WholeLineBUC := wholeLineBUCOfUniformBound Uw
    (travelingWave_U_uniformContinuous hTW hreg.U_cont) (MChi p) hUwBound
  let W₀BUC : WholeLineBUC := UaBUC - UwBUC
  have hW₀BUC : (W₀BUC : ℝ → ℝ) = W₀ := by
    funext y
    rfl
  have hHraw : movingFrameHeatOp c q
      (rawSpatialDifferenceQuotient eta d W₀) x = eta * HV + HD := by
    have hcore := movingFrameHeatOp_raw_eq_eta_add_spatialDQ_buc
      hq eta c d W₀BUC x
    rw [hW₀BUC] at hcore
    exact hcore
  have hCF (s : ℝ) :
      wholeLineCauchyCoMovingFluxSource p c hM hT Traj s = Fc s := by
    simpa only [Fc, us] using
      wholeLineCauchyCoMovingFluxSource_eq_genuineFlux_of_strip
        p c hM hT Traj hstrip s
  have hCR (s : ℝ) :
      wholeLineCauchyCoMovingReactionSource p c hM hT Traj s = Rc s := by
    simpa only [Rc, us] using
      wholeLineCauchyCoMovingReactionSource_eq_genuineReaction_of_strip
        p c hM hT Traj hstrip s
  dsimp only [Traj] at hCF hCR
  let FcBUC : ℝ → WholeLineBUC := fun s =>
    wholeLineCauchyCoMovingFluxSourceBUC p c hM hT Traj s
  have hFcBUCFun (s : ℝ) : (FcBUC s : ℝ → ℝ) = Fc s := by
    funext y
    change wholeLineCauchyCoMovingFluxSource p c hM hT Traj s y = Fc s y
    exact congrFun (hCF s) y
  have hFwEq : wholeLineTravelingWaveFlux p Uw Vw = Fw := by
    simpa only [Fw] using
      IsTravelingWave.wholeLineTravelingWaveFlux_eq_chemotaxisFlux
        p hTW hbound hreg
  have hFwDiff : Differentiable ℝ Fw := by
    intro y
    rw [← hFwEq]
    exact (hflux_has y).differentiableAt
  have hFwNN : ∀ y, ‖deriv Fw y‖₊ ≤ ⟨FD, hFD⟩ := by
    intro y
    apply NNReal.coe_le_coe.mp
    rw [← hFwEq]
    exact hfluxd y
  have hFwUC : UniformContinuous Fw :=
    (lipschitzWith_of_nnnorm_deriv_le hFwDiff hFwNN).uniformContinuous
  let FwBUC : WholeLineBUC := wholeLineBUCOfUniformBound Fw hFwUC F (by
    intro y
    rw [← hFwEq]
    exact hflux y)
  let GBUC : ℝ → WholeLineBUC := fun s => FcBUC s - FwBUC
  have hGBUCFun (s : ℝ) : (GBUC s : ℝ → ℝ) = G s := by
    funext y
    change (FcBUC s).1 y - FwBUC.1 y = Fc s y - Fw y
    rw [hFcBUCFun s]
    rfl
  have hGcx := wholeLineCauchyCoMovingGradientIntegrand_intervalIntegrable
    p hM hT ha.le (le_add_of_nonneg_right hq.le) Traj x (c := c)
  have hGcxd := wholeLineCauchyCoMovingGradientIntegrand_intervalIntegrable
    p hM hT ha.le (le_add_of_nonneg_right hq.le) Traj (x + d) (c := c)
  have hGwx0 : IntervalIntegrable (fun r =>
      movingFrameHeatGradOp c r Fw x) volume 0 q := by
    simpa only [← hFwEq] using hgrad_int_x
  have hGwxd0 : IntervalIntegrable (fun r =>
      movingFrameHeatGradOp c r Fw (x + d)) volume 0 q := by
    simpa only [← hFwEq] using hgrad_int_xd
  have hGwx : IntervalIntegrable (fun s =>
      movingFrameHeatGradOp c (a + q - s) Fw x) volume a (a + q) := by
    have hcomp := (hGwx0.comp_sub_left (a + q)).symm
    convert hcomp using 1 <;> ring
  have hGwxd : IntervalIntegrable (fun s =>
      movingFrameHeatGradOp c (a + q - s) Fw (x + d))
      volume a (a + q) := by
    have hcomp := (hGwxd0.comp_sub_left (a + q)).symm
    convert hcomp using 1 <;> ring
  have hGVx : IntervalIntegrable GV volume a (a + q) := by
    apply (hGcx.sub hGwx).congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (Measure.ae_ne volume (a + q))] with s hs hne
    rw [Set.uIoc_of_le (le_add_of_nonneg_right hq.le)] at hs
    have hlag : 0 < a + q - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
    have hsub := movingFrameHeatGradOp_sub_buc
      hlag c (FcBUC s) FwBUC x
    rw [hFcBUCFun s] at hsub
    rw [hCF s]
    exact hsub.symm
  have hGVxd : IntervalIntegrable (fun s =>
      movingFrameHeatGradOp c (a + q - s) (G s) (x + d))
      volume a (a + q) := by
    apply (hGcxd.sub hGwxd).congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (Measure.ae_ne volume (a + q))] with s hs hne
    rw [Set.uIoc_of_le (le_add_of_nonneg_right hq.le)] at hs
    have hlag : 0 < a + q - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
    have hsub := movingFrameHeatGradOp_sub_buc
      hlag c (FcBUC s) FwBUC (x + d)
    rw [hFcBUCFun s] at hsub
    rw [hCF s]
    exact hsub.symm
  have hGDeval : IntervalIntegrable (fun s => spatialDifferenceQuotient d
      (fun y => movingFrameHeatGradOp c (a + q - s) (G s) y) x)
      volume a (a + q) := by
    simpa only [spatialDifferenceQuotient] using (hGVxd.sub hGVx).div_const d
  have hGDint : IntervalIntegrable GD volume a (a + q) := by
    apply hGDeval.congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (Measure.ae_ne volume (a + q))] with s hs hne
    rw [Set.uIoc_of_le (le_add_of_nonneg_right hq.le)] at hs
    have hlag : 0 < a + q - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
    have hcomm := spatialDifferenceQuotient_movingFrameHeatGradOp
      hlag c d (GBUC s) x
    rw [hGBUCFun s] at hcomm
    simpa only [GD] using hcomm
  have hGraw :
      (∫ s in a..(a + q), movingFrameHeatGradOp c (a + q - s)
        (rawSpatialDifferenceQuotient eta d (G s)) x) =
        eta * (∫ s in a..(a + q), GV s) +
          ∫ s in a..(a + q), GD s := by
    calc
      _ = ∫ s in a..(a + q), eta * GV s + GD s := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [Measure.ae_ne volume (a + q)] with s hne hs
        rw [Set.uIoc_of_le (le_add_of_nonneg_right hq.le)] at hs
        have hlag : 0 < a + q - s := sub_pos.mpr
          (lt_of_le_of_ne hs.2 hne)
        have hcore := movingFrameHeatGradOp_raw_eq_eta_add_spatialDQ_buc
          hlag eta c d (GBUC s) x
        rw [hGBUCFun s] at hcore
        simpa only [GV, GD] using hcore
      _ = _ := by
        rw [intervalIntegral.integral_add (hGVx.const_mul eta) hGDint,
          intervalIntegral.integral_const_mul]
  let RcBUC : ℝ → WholeLineBUC := fun s =>
    wholeLineCauchyCoMovingReactionSourceBUC p c hM hT Traj s
  have hRcBUCFun (s : ℝ) : (RcBUC s : ℝ → ℝ) = Rc s := by
    funext y
    change wholeLineCauchyCoMovingReactionSource p c hM hT Traj s y = Rc s y
    exact congrFun (hCR s) y
  have hMw : 0 ≤ MChi p :=
    (hbound.pos 0).le.trans (hbound.le_MChi 0)
  have hUwMem : ∀ y, Uw y ∈ Set.Icc (0 : ℝ) (MChi p) := fun y =>
    ⟨(hbound.pos y).le, hbound.le_MChi y⟩
  let RwBUC : WholeLineBUC :=
    wholeLineCauchyTruncatedReactionBUC p (MChi p) hMw UwBUC
  have hRwBUC (y : ℝ) : (RwBUC : ℝ → ℝ) y = Rw y := by
    change wholeLineCauchyTruncatedReaction p (MChi p) Uw y = Rw y
    rw [wholeLineCauchyTruncatedReaction_eq_of_mem_Icc p hMw hUwMem]
  let QBUC : ℝ → WholeLineBUC := fun s => RcBUC s - RwBUC
  have hQBUCFun (s : ℝ) : (QBUC s : ℝ → ℝ) = Q s := by
    funext y
    change (RcBUC s).1 y - RwBUC.1 y = Rc s y - Rw y
    rw [hRcBUCFun s, hRwBUC y]
  have hRcx := wholeLineCauchyCoMovingValueIntegrand_intervalIntegrable
    p hM hT ha.le (le_add_of_nonneg_right hq.le) Traj x (c := c)
  have hRcxd := wholeLineCauchyCoMovingValueIntegrand_intervalIntegrable
    p hM hT ha.le (le_add_of_nonneg_right hq.le) Traj (x + d) (c := c)
  have hRwx0 : IntervalIntegrable (fun r =>
      movingFrameHeatOp c r Rw x) volume 0 q := by
    exact wholeLineCauchyMovingHeatOp_intervalIntegrable
            hq hR hreact_cont hreact (x := x)
  have hRwxd0 : IntervalIntegrable (fun r =>
      movingFrameHeatOp c r Rw (x + d)) volume 0 q := by
    exact wholeLineCauchyMovingHeatOp_intervalIntegrable
            hq hR hreact_cont hreact (x := x + d)
  have hRwx : IntervalIntegrable (fun s =>
      movingFrameHeatOp c (a + q - s) Rw x) volume a (a + q) := by
    have hcomp := (hRwx0.comp_sub_left (a + q)).symm
    convert hcomp using 1 <;> ring
  have hRwxd : IntervalIntegrable (fun s =>
      movingFrameHeatOp c (a + q - s) Rw (x + d))
      volume a (a + q) := by
    have hcomp := (hRwxd0.comp_sub_left (a + q)).symm
    convert hcomp using 1 <;> ring
  have hRVx : IntervalIntegrable RV volume a (a + q) := by
    apply (hRcx.sub hRwx).congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (Measure.ae_ne volume (a + q))] with s hs hne
    rw [Set.uIoc_of_le (le_add_of_nonneg_right hq.le)] at hs
    have hlag : 0 < a + q - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
    have hsub := movingFrameHeatOp_sub_buc
      hlag c (RcBUC s) RwBUC x
    rw [hRcBUCFun s] at hsub
    have hRwFun : (RwBUC : ℝ → ℝ) = Rw := funext hRwBUC
    rw [hRwFun] at hsub
    rw [hCR s]
    simpa only [RV, Q] using hsub.symm
  have hRVxd : IntervalIntegrable (fun s =>
      movingFrameHeatOp c (a + q - s) (Q s) (x + d))
      volume a (a + q) := by
    apply (hRcxd.sub hRwxd).congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (Measure.ae_ne volume (a + q))] with s hs hne
    rw [Set.uIoc_of_le (le_add_of_nonneg_right hq.le)] at hs
    have hlag : 0 < a + q - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
    have hsub := movingFrameHeatOp_sub_buc
      hlag c (RcBUC s) RwBUC (x + d)
    rw [hRcBUCFun s] at hsub
    have hRwFun : (RwBUC : ℝ → ℝ) = Rw := funext hRwBUC
    rw [hRwFun] at hsub
    rw [hCR s]
    simpa only [Q] using hsub.symm
  have hRDeval : IntervalIntegrable (fun s => spatialDifferenceQuotient d
      (fun y => movingFrameHeatOp c (a + q - s) (Q s) y) x)
      volume a (a + q) := by
    simpa only [spatialDifferenceQuotient] using (hRVxd.sub hRVx).div_const d
  have hRDint : IntervalIntegrable RD volume a (a + q) := by
    apply hRDeval.congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (Measure.ae_ne volume (a + q))] with s hs hne
    rw [Set.uIoc_of_le (le_add_of_nonneg_right hq.le)] at hs
    have hlag : 0 < a + q - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
    have hcomm := spatialDifferenceQuotient_movingFrameHeatOp
      hlag c d (QBUC s) x
    rw [hQBUCFun s] at hcomm
    simpa only [RD] using hcomm
  have hRraw :
      (∫ s in a..(a + q), movingFrameHeatOp c (a + q - s)
        (rawSpatialDifferenceQuotient eta d (Q s)) x) =
        eta * (∫ s in a..(a + q), RV s) +
          ∫ s in a..(a + q), RD s := by
    calc
      _ = ∫ s in a..(a + q), eta * RV s + RD s := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [Measure.ae_ne volume (a + q)] with s hne hs
        rw [Set.uIoc_of_le (le_add_of_nonneg_right hq.le)] at hs
        have hlag : 0 < a + q - s := sub_pos.mpr
          (lt_of_le_of_ne hs.2 hne)
        have hcore := movingFrameHeatOp_raw_eq_eta_add_spatialDQ_buc
          hlag eta c d (QBUC s) x
        rw [hQBUCFun s] at hcore
        simpa only [RV, RD] using hcore
      _ = _ := by
        rw [intervalIntegral.integral_add (hRVx.const_mul eta) hRDint,
          intervalIntegral.integral_const_mul]
  calc
    rawSpatialDifferenceQuotient eta d W₁ x =
        eta * W₁ x + spatialDifferenceQuotient d W₁ x := rfl
    _ = eta * (HV + (-p.χ) * (∫ s in a..(a + q), GV s) +
          ∫ s in a..(a + q), RV s) +
        (HD + (-p.χ) * (∫ s in a..(a + q), GD s) +
          ∫ s in a..(a + q), RD s) := by rw [hval, hdq]
    _ = (eta * HV + HD) +
        (-p.χ) * (eta * (∫ s in a..(a + q), GV s) +
          ∫ s in a..(a + q), GD s) +
        (eta * (∫ s in a..(a + q), RV s) +
          ∫ s in a..(a + q), RD s) := by ring
    _ = _ := by rw [← hHraw, ← hGraw, ← hRraw]
