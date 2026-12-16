-- Prove2me | solution 1 for Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_restart_identity
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:33:49.804081+00:00
-- url     : https://prove2.me/submissions/17363518-34bc-42b2-a031-9cf9779b82a1

import Definitions.hex_78.hex_f7.Def_Chemotaxis_Paper1_TravelingWaveEstimates
import Definitions.hex_41.hex_f9.Def_Chemotaxis_Paper1_WavePositiveLeftEndpoint
import Definitions.hex_be.hex_1a.Def_Chemotaxis_Paper1_WholeLineCauchyC2Bootstrap
import Definitions.hex_96.hex_61.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityPositiveRestartDQ
import Mathlib
import Theorems.hex_61.hex_28.Thm_Chemotaxis_Paper1_bounded_solution_unique_of_iteratedDeriv_two_eq
import Theorems.hex_b2.hex_f8.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_coMoving_restart_identity

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.PDE
open MeasureTheory Filter Topology Real
noncomputable section
theorem heatSemigroup_add {f g : ℝ → ℝ} {t : ℝ} (x : ℝ)
    (hf : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * f y))
    (hg : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * g y)) :
    heatSemigroup t (fun y => f y + g y) x =
    heatSemigroup t f x + heatSemigroup t g x := by
  simpa [heatSemigroup, mul_add] using MeasureTheory.integral_add hf hg
theorem modifiedSemigroup_add {f g : ℝ → ℝ} {t : ℝ} (x : ℝ)
    (hf : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * f y))
    (hg : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * g y)) :
    modifiedSemigroup t (fun y => f y + g y) x =
    modifiedSemigroup t f x + modifiedSemigroup t g x := by
  unfold modifiedSemigroup
  rw [heatSemigroup_add x hf hg]
  ring
theorem modifiedSemigroup_add_bounded {f g : ℝ → ℝ} {Mf Mg t : ℝ}
    (hf_bound : ∀ x, |f x| ≤ Mf) (hg_bound : ∀ x, |g x| ≤ Mg)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
    (ht : 0 < t) :
    ∀ x, modifiedSemigroup t (fun y => f y + g y) x =
      modifiedSemigroup t f x + modifiedSemigroup t g x := by
  intro x
  exact modifiedSemigroup_add x
    (heatKernel_mul_bounded_integrable ht x hf_bound hf_meas)
    (heatKernel_mul_bounded_integrable ht x hg_bound hg_meas)
theorem modifiedSemigroup_const_mul (a : ℝ) (f : ℝ → ℝ) (t x : ℝ) :
    modifiedSemigroup t (fun y => a * f y) x =
    a * modifiedSemigroup t f x := by
  unfold modifiedSemigroup
  rw [heatSemigroup_const_mul]
  ring
theorem heatSemigroup_sub {f g : ℝ → ℝ} {t : ℝ} (x : ℝ)
    (hf : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * f y))
    (hg : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * g y)) :
    heatSemigroup t (fun y => f y - g y) x =
    heatSemigroup t f x - heatSemigroup t g x := by
  simpa [heatSemigroup, mul_sub] using MeasureTheory.integral_sub hf hg
theorem modifiedSemigroup_sub {f g : ℝ → ℝ} {t : ℝ} (x : ℝ)
    (hf : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * f y))
    (hg : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * g y)) :
    modifiedSemigroup t (fun y => f y - g y) x =
    modifiedSemigroup t f x - modifiedSemigroup t g x := by
  unfold modifiedSemigroup
  rw [heatSemigroup_sub x hf hg]
  ring
theorem modifiedSemigroup_sub_bounded {f g : ℝ → ℝ} {Mf Mg t : ℝ}
    (hf_bound : ∀ x, |f x| ≤ Mf) (hg_bound : ∀ x, |g x| ≤ Mg)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
    (ht : 0 < t) :
    ∀ x, modifiedSemigroup t (fun y => f y - g y) x =
      modifiedSemigroup t f x - modifiedSemigroup t g x := by
  intro x
  exact modifiedSemigroup_sub x
    (heatKernel_mul_bounded_integrable ht x hf_bound hf_meas)
    (heatKernel_mul_bounded_integrable ht x hg_bound hg_meas)
end
end Chemotaxis.PDE
end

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
/-- Strong continuity at the restart endpoint survives the moving spatial
translation. -/
theorem wholeLineCauchyMovingHeatBUCTotalVal_continuousAt_zero
    (c : ℝ) (f : WholeLineBUC) (x : ℝ) :
    ContinuousAt (fun t : ℝ =>
      wholeLineCauchyMovingHeatBUCTotalVal c t f x) 0 := by
  have hpair : ContinuousAt (fun t : ℝ =>
      (wholeLineCauchyHeatBUCTotal t f, x + c * t)) 0 :=
    (wholeLineCauchyHeatBUCTotal_continuousAt_zero f).prodMk
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt)
  have heval : Continuous (fun z : WholeLineBUC × ℝ => z.1.1 z.2) := by
    fun_prop
  exact heval.continuousAt.comp hpair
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
/-- Two integrations by parts move the modified heat Hessian from the
Gaussian kernel onto a bounded `C2` input. -/
theorem wholeLineCauchyHeatHessOp_eq_heatOp_secondDeriv
    {f : ℝ → ℝ} {t x C D E : ℝ}
    (ht : 0 < t)
    (hf : ∀ y, |f y| ≤ C)
    (hfd : ∀ y, |deriv f y| ≤ D)
    (hfdd : ∀ y, |deriv (deriv f) y| ≤ E)
    (hfderiv : ∀ y, HasDerivAt f (deriv f y) y)
    (hfdderiv : ∀ y, HasDerivAt (deriv f) (deriv (deriv f) y) y)
    (hfdcont : Continuous (deriv f))
    (hfddcont : Continuous (deriv (deriv f))) :
    wholeLineCauchyHeatHessOp t f x =
      wholeLineCauchyHeatOp t (deriv (deriv f)) x := by
  calc
    wholeLineCauchyHeatHessOp t f x =
        wholeLineCauchyHeatGradOp t (deriv f) x :=
      wholeLineCauchyHeatHessOp_eq_gradOp_deriv
        ht hf hfd hfderiv hfdcont
    _ = wholeLineCauchyHeatOp t (deriv (deriv f)) x :=
      wholeLineCauchyHeatGradOp_eq_heatOp_deriv
        ht hfd hfdd hfdderiv hfddcont
/-- Moving-frame generator with all spatial derivatives transferred to the
input. -/
theorem wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_bounded_C2
    {c : ℝ} {f : ℝ → ℝ} {t x C D E : ℝ}
    (ht : 0 < t) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ y, |f y| ≤ C)
    (hfd : ∀ y, |deriv f y| ≤ D)
    (hfdd : ∀ y, |deriv (deriv f) y| ≤ E)
    (hfderiv : ∀ y, HasDerivAt f (deriv f y) y)
    (hfdderiv : ∀ y, HasDerivAt (deriv f) (deriv (deriv f) y) y)
    (hfdcont : Continuous (deriv f))
    (hfddcont : Continuous (deriv (deriv f))) :
    HasDerivAt (fun s : ℝ => wholeLineCauchyMovingHeatOp c s f x)
      (wholeLineCauchyHeatOp t (deriv (deriv f)) (x + c * t) +
        c * wholeLineCauchyHeatOp t (deriv f) (x + c * t) -
        wholeLineCauchyHeatOp t f (x + c * t)) t := by
  refine (wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_bounded_C1
    ht hC hD hf hfd hfderiv hfdcont).congr_deriv ?_
  rw [wholeLineCauchyHeatHessOp_eq_heatOp_secondDeriv
    ht hf hfd hfdd hfderiv hfdderiv hfdcont hfddcont]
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
/-- If a bounded `C2` profile solves the stationary equation for the moving
generator, differentiation of its moving heat orbit gives minus the moved
source. -/
theorem wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_stationary_balance
    {c : ℝ} {f source : ℝ → ℝ} {t x C D E : ℝ}
    (ht : 0 < t) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ y, |f y| ≤ C)
    (hfd : ∀ y, |deriv f y| ≤ D)
    (hfdd : ∀ y, |deriv (deriv f) y| ≤ E)
    (hfderiv : ∀ y, HasDerivAt f (deriv f y) y)
    (hfdderiv : ∀ y, HasDerivAt (deriv f) (deriv (deriv f) y) y)
    (hfdcont : Continuous (deriv f))
    (hfddcont : Continuous (deriv (deriv f)))
    (hbalance : ∀ y,
      deriv (deriv f) y + c * deriv f y - f y = -source y) :
    HasDerivAt (fun r : ℝ => wholeLineCauchyMovingHeatOp c r f x)
      (-wholeLineCauchyMovingHeatOp c t source x) t := by
  have hgen := wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_bounded_C2
    (c := c) (x := x)
    ht hC hD hf hfd hfdd hfderiv hfdderiv hfdcont hfddcont
  apply hgen.congr_deriv
  let z := x + c * t
  have hfdd_meas : AEStronglyMeasurable (deriv (deriv f)) volume :=
    hfddcont.aestronglyMeasurable
  have hfd_meas : AEStronglyMeasurable (deriv f) volume :=
    hfdcont.aestronglyMeasurable
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.2 (fun y => (hfderiv y).continuousAt)
  have hf_meas : AEStronglyMeasurable f volume := hf_cont.aestronglyMeasurable
  have hcfd : ∀ y, |c * deriv f y| ≤ |c| * D := by
    intro y
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hfd y) (abs_nonneg c)
  have hcfd_meas : AEStronglyMeasurable (fun y => c * deriv f y) volume :=
    hfd_meas.const_mul c
  have hsum : ∀ y,
      |deriv (deriv f) y + c * deriv f y| ≤ E + |c| * D := by
    intro y
    exact (abs_add_le _ _).trans (add_le_add (hfdd y) (hcfd y))
  have hsum_meas : AEStronglyMeasurable
      (fun y => deriv (deriv f) y + c * deriv f y) volume :=
    hfdd_meas.add hcfd_meas
  have hadd := modifiedSemigroup_add_bounded hfdd hcfd
    hfdd_meas hcfd_meas ht z
  have hsub := modifiedSemigroup_sub_bounded hsum hf
    hsum_meas hf_meas ht z
  have hcmul := modifiedSemigroup_const_mul c (deriv f) t z
  have hpoint : (fun y =>
      deriv (deriv f) y + c * deriv f y - f y) = fun y => -source y := by
    funext y
    exact hbalance y
  unfold wholeLineCauchyMovingHeatOp wholeLineCauchyHeatOp
  rw [← hcmul, ← hadd, ← hsub, hpoint, modifiedSemigroup_neg]
/-- Actual stationary mild identity for the moving generator `dxx+c*dx-I`.
The time integral is written in lag variables, so the only endpoint issue is
the BUC strong continuity of the homogeneous orbit at lag zero. -/
theorem wholeLine_stationary_mild_identity_of_bounded_C2
    {c : ℝ} {f source : ℝ → ℝ} {t x C D E M : ℝ}
    (ht : 0 < t) (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hf : ∀ y, |f y| ≤ C)
    (hfd : ∀ y, |deriv f y| ≤ D)
    (hfdd : ∀ y, |deriv (deriv f) y| ≤ E)
    (hfderiv : ∀ y, HasDerivAt f (deriv f y) y)
    (hfdderiv : ∀ y, HasDerivAt (deriv f) (deriv (deriv f) y) y)
    (hfdcont : Continuous (deriv f))
    (hfddcont : Continuous (deriv (deriv f)))
    (hfunif : UniformContinuous f)
    (hsource_cont : Continuous source)
    (hsource_bound : ∀ y, |source y| ≤ M)
    (hbalance : ∀ y,
      deriv (deriv f) y + c * deriv f y - f y = -source y) :
    f x = wholeLineCauchyMovingHeatOp c t f x +
      ∫ r in (0 : ℝ)..t, wholeLineCauchyMovingHeatOp c r source x := by
  let fBUC : WholeLineBUC := wholeLineBUCOfUniformBound f hfunif C hf
  let path : ℝ → ℝ := fun r => wholeLineCauchyMovingHeatOp c r f x
  let sourcePath : ℝ → ℝ := fun r =>
    wholeLineCauchyMovingHeatOp c r source x
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) t,
      HasDerivAt path (-sourcePath r) r := by
    intro r hr
    exact wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_stationary_balance
      hr.1 hC hD hf hfd hfdd hfderiv hfdderiv hfdcont hfddcont hbalance
  have hint : IntervalIntegrable (fun r => -sourcePath r) volume 0 t :=
    (wholeLineCauchyMovingHeatOp_intervalIntegrable ht hM
      hsource_cont hsource_bound).neg
  have hzero : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
    have htotal : Tendsto
        (fun r : ℝ => wholeLineCauchyMovingHeatBUCTotalVal c r fBUC x)
        (𝓝[>] (0 : ℝ))
        (𝓝 (wholeLineCauchyMovingHeatBUCTotalVal c 0 fBUC x)) :=
      (wholeLineCauchyMovingHeatBUCTotalVal_continuousAt_zero c fBUC x).continuousWithinAt
    have heq : path =ᶠ[𝓝[>] (0 : ℝ)] fun r =>
        wholeLineCauchyMovingHeatBUCTotalVal c r fBUC x := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (wholeLineCauchyMovingHeatBUCTotalVal_of_pos hr fBUC x).symm
    simpa [path, fBUC] using htotal.congr' heq.symm
  have htend : Tendsto path (𝓝[<] t)
      (𝓝 (wholeLineCauchyMovingHeatOp c t f x)) := by
    have hcont : ContinuousAt path t := by
      simpa [path] using
        (wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_stationary_balance
          (x := x) ht hC hD hf hfd hfdd hfderiv hfdderiv hfdcont hfddcont
          hbalance).continuousAt
    exact hcont.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    ht hderiv hint hzero htend
  rw [intervalIntegral.integral_neg] at hftc
  dsimp [path, sourcePath] at hftc
  linarith
/-- Exact stationary balance for the moving generator. -/
theorem wholeLineTravelingWave_movingGenerator_balance
    (p : CMParams) {c x : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V) :
    deriv (deriv U) x + c * deriv U x - U x +
      wholeLineTravelingWaveShiftedSource p U V x = 0 := by
  have hode := hTW.ode_U x
  have hiter : iteratedDeriv 2 U = deriv (deriv U) := by
    rw [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ]
    rw [show 1 = 0 + 1 by norm_num, iteratedDeriv_succ]
    rfl
  rw [hiter] at hode
  change deriv (deriv U) x + c * deriv U x -
      p.χ * deriv (fun y => (U y) ^ p.m * deriv V y) x +
      U x * (1 - (U x) ^ p.α) = 0 at hode
  unfold wholeLineTravelingWaveShiftedSource wholeLineTravelingWaveFlux
    wholeLineCauchyShiftedReaction wholeLineLogisticSource reactionFun
  linear_combination hode
/-- Traveling-wave specialization of the actual stationary mild identity.
The remaining hypotheses are precisely global bounds and continuity of the
second derivative/source needed to justify the whole-line Gaussian FTC; the
stationary equation itself is discharged by `Chemotaxis.Paper1.IsTravelingWave.ode_U`. -/
theorem IsTravelingWave.stationary_mild_identity
    (p : CMParams) {c t x D E M : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (ht : 0 < t) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hUd : ∀ y, |deriv U y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv U) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv U)))
    (hsource_cont : Continuous
      (wholeLineTravelingWaveShiftedSource p U V))
    (hsource_bound : ∀ y,
      |wholeLineTravelingWaveShiftedSource p U V y| ≤ M) :
    U x = wholeLineCauchyMovingHeatOp c t U x +
      ∫ r in (0 : ℝ)..t,
        wholeLineCauchyMovingHeatOp c r
          (wholeLineTravelingWaveShiftedSource p U V) x := by
  have hC : 0 ≤ MChi p :=
    le_trans (hbound.pos 0).le (hbound.le_MChi 0)
  apply wholeLine_stationary_mild_identity_of_bounded_C2
    ht hC hD hM (fun y => by
      rw [abs_of_pos (hbound.pos y)]
      exact hbound.le_MChi y)
    hUd hUdd
    (fun y => (hreg.U_diff y).hasDerivAt)
    (fun y => (hreg.deriv_U_diff y).hasDerivAt)
    hreg.deriv_U_cont hUddcont
    (travelingWave_U_uniformContinuous hTW hreg.U_cont)
    hsource_cont hsource_bound
  intro y
  have hbal := wholeLineTravelingWave_movingGenerator_balance
    p hTW (x := y)
  linarith
/-- Moving heat applied to the stationary shifted source splits into the
kernel-gradient flux leg and the shifted reaction leg. -/
theorem wholeLineTravelingWaveShiftedSource_movingHeat_eq
    (p : CMParams) {c t x F D R : ℝ} {U V : ℝ → ℝ}
    (ht : 0 < t)
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p U V y| ≤ F)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p U V) y| ≤ D)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p U V)
      (deriv (wholeLineTravelingWaveFlux p U V) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p U V)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p U y| ≤ R)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p U)) :
    movingFrameHeatOp c t
        (wholeLineTravelingWaveShiftedSource p U V) x =
      (-p.χ) * movingFrameHeatGradOp c t
        (wholeLineTravelingWaveFlux p U V) x +
      movingFrameHeatOp c t
        (wholeLineCauchyShiftedReaction p U) x := by
  let z := x + c * t
  have hscaled : ∀ y,
      |-p.χ * deriv (wholeLineTravelingWaveFlux p U V) y| ≤ |p.χ| * D := by
    intro y
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (hfluxd y) (abs_nonneg p.χ)
  have hscaled_meas : AEStronglyMeasurable
      (fun y => -p.χ * deriv (wholeLineTravelingWaveFlux p U V) y) volume :=
    hfluxd_cont.aestronglyMeasurable.const_mul (-p.χ)
  have hreact_meas : AEStronglyMeasurable
      (wholeLineCauchyShiftedReaction p U) volume :=
    hreact_cont.aestronglyMeasurable
  have hadd := modifiedSemigroup_add_bounded hscaled hreact
    hscaled_meas hreact_meas ht z
  have hcmul := modifiedSemigroup_const_mul (-p.χ)
    (deriv (wholeLineTravelingWaveFlux p U V)) t z
  have hgrad := wholeLineCauchyHeatGradOp_eq_heatOp_deriv
    (x := z) ht hflux hfluxd hflux_has hfluxd_cont
  unfold movingFrameHeatOp movingFrameHeatGradOp
    wholeLineTravelingWaveShiftedSource wholeLineCauchyHeatOp at *
  rw [hadd, hcmul, ← hgrad]
/-- Stationary traveling-wave mild formula in the same divergence/value
splitting used by the canonical Cauchy restart. -/
theorem IsTravelingWave.stationary_divergence_mild_identity
    (p : CMParams) {c t x D E F FD R : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (ht : 0 < t) (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hR : 0 ≤ R)
    (hUd : ∀ y, |deriv U y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv U) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv U)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p U V y| ≤ F)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p U V) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p U V)
      (deriv (wholeLineTravelingWaveFlux p U V) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p U V)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p U y| ≤ R)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p U))
    (hgrad_int : IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p U V) x) volume 0 t) :
    U x = movingFrameHeatOp c t U x +
      (-p.χ) * (∫ r in (0 : ℝ)..t,
        movingFrameHeatGradOp c r
          (wholeLineTravelingWaveFlux p U V) x) +
      ∫ r in (0 : ℝ)..t,
        movingFrameHeatOp c r
          (wholeLineCauchyShiftedReaction p U) x := by
  have hsource_cont : Continuous
      (wholeLineTravelingWaveShiftedSource p U V) := by
    unfold wholeLineTravelingWaveShiftedSource
    exact (hfluxd_cont.const_mul (-p.χ)).add hreact_cont
  have hsource_bound : ∀ y,
      |wholeLineTravelingWaveShiftedSource p U V y| ≤ |p.χ| * FD + R := by
    intro y
    unfold wholeLineTravelingWaveShiftedSource
    calc
      |-p.χ * deriv (wholeLineTravelingWaveFlux p U V) y +
          wholeLineCauchyShiftedReaction p U y| ≤
        |-p.χ * deriv (wholeLineTravelingWaveFlux p U V) y| +
          |wholeLineCauchyShiftedReaction p U y| := abs_add_le _ _
      _ ≤ |p.χ| * FD + R := by
        rw [abs_mul, abs_neg]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (hfluxd y) (abs_nonneg p.χ))
          (hreact y)
  have hvalue := IsTravelingWave.stationary_mild_identity p hTW hbound hreg ht hD
    (add_nonneg (mul_nonneg (abs_nonneg p.χ) hFD) hR)
    hUd hUdd hUddcont hsource_cont hsource_bound (x := x)
  have hreact_int : IntervalIntegrable
      (fun r : ℝ => movingFrameHeatOp c r
        (wholeLineCauchyShiftedReaction p U) x) volume 0 t := by
    exact wholeLineCauchyMovingHeatOp_intervalIntegrable
      ht hR hreact_cont hreact
  have hsplit :
      (∫ r in (0 : ℝ)..t,
        movingFrameHeatOp c r
          (wholeLineTravelingWaveShiftedSource p U V) x) =
      (-p.χ) * (∫ r in (0 : ℝ)..t,
        movingFrameHeatGradOp c r
          (wholeLineTravelingWaveFlux p U V) x) +
      ∫ r in (0 : ℝ)..t,
        movingFrameHeatOp c r
          (wholeLineCauchyShiftedReaction p U) x := by
    calc
      _ = ∫ r in (0 : ℝ)..t,
          ((-p.χ) * movingFrameHeatGradOp c r
              (wholeLineTravelingWaveFlux p U V) x +
            movingFrameHeatOp c r
              (wholeLineCauchyShiftedReaction p U) x) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with r hr
        rw [Set.uIoc_of_le ht.le] at hr
        exact wholeLineTravelingWaveShiftedSource_movingHeat_eq
          p hr.1 hflux hfluxd hflux_has hfluxd_cont hreact hreact_cont
      _ = _ := by
        rw [intervalIntegral.integral_add (hgrad_int.const_mul (-p.χ))
          hreact_int, intervalIntegral.integral_const_mul]
  have hvalue' : U x = movingFrameHeatOp c t U x +
      ∫ r in (0 : ℝ)..t,
        movingFrameHeatOp c r
          (wholeLineTravelingWaveShiftedSource p U V) x := by
    simpa [wholeLineCauchyMovingHeatOp, movingFrameHeatOp] using hvalue
  rw [hsplit] at hvalue'
  simpa [add_assoc] using hvalue'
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
/-- The stationary traveling-wave divergence mild identity rewritten on the
same absolute-time window `[a,a+q]` as a canonical restart. -/
theorem IsTravelingWave.stationary_divergence_mild_identity_on_window
    (p : CMParams) {a c q x D E F FD R : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (hq : 0 < q) (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hR : 0 ≤ R)
    (hUd : ∀ y, |deriv U y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv U) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv U)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p U V y| ≤ F)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p U V) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p U V)
      (deriv (wholeLineTravelingWaveFlux p U V) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p U V)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p U y| ≤ R)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p U))
    (hgrad_int : IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p U V) x) volume 0 q) :
    U x = movingFrameHeatOp c q U x +
      (-p.χ) * (∫ s in a..(a + q),
        movingFrameHeatGradOp c (a + q - s)
          (wholeLineTravelingWaveFlux p U V) x) +
      ∫ s in a..(a + q),
        movingFrameHeatOp c (a + q - s)
          (wholeLineCauchyShiftedReaction p U) x := by
  have hbase := IsTravelingWave.stationary_divergence_mild_identity
    p hTW hbound hreg hq hD hFD hR hUd hUdd hUddcont
      hflux hfluxd hflux_has hfluxd_cont hreact hreact_cont hgrad_int
      (x := x)
  let G : ℝ → ℝ := fun r =>
    movingFrameHeatGradOp c r
      (wholeLineTravelingWaveFlux p U V) x
  let Q : ℝ → ℝ := fun r =>
    movingFrameHeatOp c r
      (wholeLineCauchyShiftedReaction p U) x
  have hGchange : (∫ r in (0 : ℝ)..q, G r) =
      ∫ s in a..(a + q), G (a + q - s) := by
    simp
  have hQchange : (∫ r in (0 : ℝ)..q, Q r) =
      ∫ s in a..(a + q), Q (a + q - s) := by
    simp
  change U x = movingFrameHeatOp c q U x +
      (-p.χ) * (∫ r in (0 : ℝ)..q, G r) +
      ∫ r in (0 : ℝ)..q, Q r at hbase
  rw [hGchange, hQchange] at hbase
  simpa [G, Q] using hbase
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

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval NNReal
open Chemotaxis

theorem solution
    (p : CMParams) {M T a q c x D E F FD R : ℝ}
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
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 q) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let za : Set.Icc (0 : ℝ) T :=
      ⟨a, ha.le, (le_add_of_nonneg_right hq.le).trans haq⟩
    let zaq : Set.Icc (0 : ℝ) T :=
      ⟨a + q, (add_pos ha hq).le, haq⟩
    let us : ℝ → ℝ → ℝ := fun s y =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s)
    (Traj zaq).1 (x + c * (a + q)) - Uw x =
      movingFrameHeatOp c q
        (fun y => (Traj za).1 (y + c * a) - Uw y) x +
      (-p.χ) * (∫ s in a..(a + q),
        movingFrameHeatGradOp c (a + q - s)
          (fun y => wholeLineChemotaxisFlux p (us s) y -
            wholeLineChemotaxisFlux p Uw y) x) +
      ∫ s in a..(a + q),
        movingFrameHeatOp c (a + q - s)
          (fun y => wholeLineCauchyShiftedReaction p (us s) y -
            wholeLineCauchyShiftedReaction p Uw y) x := by
  dsimp only
  let Traj : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let za : Set.Icc (0 : ℝ) T :=
    ⟨a, ha.le, (le_add_of_nonneg_right hq.le).trans haq⟩
  let zaq : Set.Icc (0 : ℝ) T :=
    ⟨a + q, (add_pos ha hq).le, haq⟩
  let us : ℝ → ℝ → ℝ := fun s y =>
    (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s)
  let Fw : ℝ → ℝ := wholeLineChemotaxisFlux p Uw
  let Rw : ℝ → ℝ := wholeLineCauchyShiftedReaction p Uw
  let Fc : ℝ → ℝ → ℝ := fun s => wholeLineChemotaxisFlux p (us s)
  let Rc : ℝ → ℝ → ℝ := fun s => wholeLineCauchyShiftedReaction p (us s)
  let Hc : ℝ := movingFrameHeatOp c q
    (fun y => (Traj za).1 (y + c * a)) x
  let Hw : ℝ := movingFrameHeatOp c q Uw x
  let Gc : ℝ → ℝ := fun s => movingFrameHeatGradOp c (a + q - s)
    (Fc s) x
  let Gw : ℝ → ℝ := fun s => movingFrameHeatGradOp c (a + q - s)
    Fw x
  let Qc : ℝ → ℝ := fun s => movingFrameHeatOp c (a + q - s)
    (Rc s) x
  let Qw : ℝ → ℝ := fun s => movingFrameHeatOp c (a + q - s)
    Rw x
  have hcan := wholeLineCauchyBUCMildFixedPoint_coMoving_restart_identity
    p hM hT u₀ hsmall ha hq haq hstrip (c := c) (x := x)
  dsimp only at hcan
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
  simp_rw [hCF, hCR] at hcan
  have hwave := IsTravelingWave.stationary_divergence_mild_identity_on_window
    p hTW hbound hreg hq hD hFD hR hUd hUdd hUddcont
      hflux hfluxd hflux_has hfluxd_cont hreact hreact_cont
      hgrad_int_x (a := a) (x := x)
  have hFwEq : wholeLineTravelingWaveFlux p Uw Vw = Fw := by
    simpa only [Fw] using
      IsTravelingWave.wholeLineTravelingWaveFlux_eq_chemotaxisFlux
        p hTW hbound hreg
  rw [hFwEq] at hwave
  change (Traj zaq).1 (x + c * (a + q)) =
    Hc + (-p.χ) * (∫ s in a..(a + q), Gc s) +
      ∫ s in a..(a + q), Qc s at hcan
  change Uw x = Hw + (-p.χ) * (∫ s in a..(a + q), Gw s) +
      ∫ s in a..(a + q), Qw s at hwave
  let UaBUC : WholeLineBUC := wholeLineBUCTranslate (c * a) (Traj za)
  have hUwBound : ∀ y, |Uw y| ≤ MChi p := by
    intro y
    rw [abs_of_pos (hbound.pos y)]
    exact hbound.le_MChi y
  let UwBUC : WholeLineBUC := wholeLineBUCOfUniformBound Uw
    (travelingWave_U_uniformContinuous hTW hreg.U_cont) (MChi p) hUwBound
  have hHsub : movingFrameHeatOp c q
      (fun y => (Traj za).1 (y + c * a) - Uw y) x = Hc - Hw := by
    exact movingFrameHeatOp_sub_buc hq c UaBUC UwBUC x
  let FcBUC : ℝ → WholeLineBUC := fun s =>
    wholeLineCauchyCoMovingFluxSourceBUC p c hM hT Traj s
  have hFcBUCFun (s : ℝ) : (FcBUC s : ℝ → ℝ) = Fc s := by
    funext y
    change wholeLineCauchyCoMovingFluxSource p c hM hT Traj s y = Fc s y
    exact congrFun (hCF s) y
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
  have hGc_int : IntervalIntegrable Gc volume a (a + q) := by
    have hbase := wholeLineCauchyCoMovingGradientIntegrand_intervalIntegrable
      p hM hT ha.le (le_add_of_nonneg_right hq.le) Traj x (c := c)
    apply hbase.congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [hCF s]
  have hGw_int : IntervalIntegrable Gw volume a (a + q) := by
    have hbase : IntervalIntegrable (fun r =>
        movingFrameHeatGradOp c r Fw x) volume 0 q := by
      simpa only [← hFwEq] using hgrad_int_x
    have hcomp := (hbase.comp_sub_left (a + q)).symm
    convert hcomp using 1 <;> ring
  have hGsub :
      (∫ s in a..(a + q), movingFrameHeatGradOp c (a + q - s)
        (fun y => Fc s y - Fw y) x) =
        (∫ s in a..(a + q), Gc s) - ∫ s in a..(a + q), Gw s := by
    calc
      _ = ∫ s in a..(a + q), Gc s - Gw s := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [Measure.ae_ne volume (a + q)] with s hne hs
        rw [Set.uIoc_of_le (le_add_of_nonneg_right hq.le)] at hs
        have hlag : 0 < a + q - s := sub_pos.mpr
          (lt_of_le_of_ne hs.2 hne)
        have hsub := movingFrameHeatGradOp_sub_buc
          hlag c (FcBUC s) FwBUC x
        rw [hFcBUCFun s] at hsub
        exact hsub
      _ = _ := intervalIntegral.integral_sub hGc_int hGw_int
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
  have hQc_int : IntervalIntegrable Qc volume a (a + q) := by
    have hbase := wholeLineCauchyCoMovingValueIntegrand_intervalIntegrable
      p hM hT ha.le (le_add_of_nonneg_right hq.le) Traj x (c := c)
    apply hbase.congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [hCR s]
  have hQw_int : IntervalIntegrable Qw volume a (a + q) := by
    have hbase : IntervalIntegrable (fun r =>
        movingFrameHeatOp c r Rw x) volume 0 q := by
      exact wholeLineCauchyMovingHeatOp_intervalIntegrable
              hq hR hreact_cont hreact (x := x)
    have hcomp := (hbase.comp_sub_left (a + q)).symm
    convert hcomp using 1 <;> ring
  have hRsub :
      (∫ s in a..(a + q), movingFrameHeatOp c (a + q - s)
        (fun y => Rc s y - Rw y) x) =
        (∫ s in a..(a + q), Qc s) - ∫ s in a..(a + q), Qw s := by
    calc
      _ = ∫ s in a..(a + q), Qc s - Qw s := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [Measure.ae_ne volume (a + q)] with s hne hs
        rw [Set.uIoc_of_le (le_add_of_nonneg_right hq.le)] at hs
        have hlag : 0 < a + q - s := sub_pos.mpr
          (lt_of_le_of_ne hs.2 hne)
        have hsub := movingFrameHeatOp_sub_buc
          hlag c (RcBUC s) RwBUC x
        rw [hRcBUCFun s] at hsub
        have hRwFun : (RwBUC : ℝ → ℝ) = Rw := funext hRwBUC
        rw [hRwFun] at hsub
        simpa only [Qc, Qw] using hsub
      _ = _ := intervalIntegral.integral_sub hQc_int hQw_int
  calc
    (Traj zaq).1 (x + c * (a + q)) - Uw x =
        (Hc + (-p.χ) * (∫ s in a..(a + q), Gc s) +
          ∫ s in a..(a + q), Qc s) -
        (Hw + (-p.χ) * (∫ s in a..(a + q), Gw s) +
          ∫ s in a..(a + q), Qw s) := by rw [hcan, hwave]
    _ = (Hc - Hw) +
        (-p.χ) * ((∫ s in a..(a + q), Gc s) -
          ∫ s in a..(a + q), Gw s) +
        ((∫ s in a..(a + q), Qc s) -
          ∫ s in a..(a + q), Qw s) := by ring
    _ = _ := by rw [← hHsub, ← hGsub, ← hRsub]
