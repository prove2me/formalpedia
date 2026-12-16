-- Prove2me | solution 1 for Chemotaxis.Paper1.IsTravelingWave.stationary_divergence_mild_spatialDQ_identity
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:43:48.229983+00:00
-- url     : https://prove2.me/submissions/ab7d1a50-c951-4ff2-8d77-391cd259736f

import Definitions.hex_78.hex_f7.Def_Chemotaxis_Paper1_TravelingWaveEstimates
import Definitions.hex_26.hex_4c.Def_Chemotaxis_Paper1_WholeLineCauchySemigroupRestart
import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_39.hex_cf.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityDQCommutation
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Mathlib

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
theorem spatialDifferenceQuotient_intervalIntegral
    {a b h x : ℝ} {F : ℝ → ℝ → ℝ}
    (hFx : IntervalIntegrable (fun s => F s x) volume a b)
    (hFxh : IntervalIntegrable (fun s => F s (x + h)) volume a b) :
    spatialDifferenceQuotient h (fun y => ∫ s in a..b, F s y) x =
      ∫ s in a..b, spatialDifferenceQuotient h (F s) x := by
  unfold spatialDifferenceQuotient
  change ((∫ s in a..b, F s (x + h)) -
      ∫ s in a..b, F s x) / h =
    ∫ s in a..b, (F s (x + h) - F s x) / h
  rw [← intervalIntegral.integral_sub hFxh hFx]
  simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const]
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction Interval NNReal
open Chemotaxis

theorem solution
    (p : CMParams) {c q d x D E F FD R : ℝ} {U V : ℝ → ℝ}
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
    (hgrad_int_x : IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p U V) x) volume 0 q)
    (hgrad_int_xd : IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p U V) (x + d)) volume 0 q) :
    spatialDifferenceQuotient d U x =
      movingFrameHeatOp c q (spatialDifferenceQuotient d U) x +
      (-p.χ) * (∫ r in (0 : ℝ)..q,
        movingFrameHeatGradOp c r
          (spatialDifferenceQuotient d
            (wholeLineTravelingWaveFlux p U V)) x) +
      ∫ r in (0 : ℝ)..q,
        movingFrameHeatOp c r
          (spatialDifferenceQuotient d
            (wholeLineCauchyShiftedReaction p U)) x := by
  let Flux : ℝ → ℝ := wholeLineTravelingWaveFlux p U V
  let React : ℝ → ℝ := wholeLineCauchyShiftedReaction p U
  let H₀ : ℝ → ℝ := fun y => movingFrameHeatOp c q U y
  let G : ℝ → ℝ → ℝ := fun r y =>
    movingFrameHeatGradOp c r Flux y
  let Q : ℝ → ℝ → ℝ := fun r y =>
    movingFrameHeatOp c r React y
  have hx : U x = H₀ x + (-p.χ) * (∫ r in (0 : ℝ)..q, G r x) +
      ∫ r in (0 : ℝ)..q, Q r x := by
    simpa [H₀, G, Q, Flux, React] using
      IsTravelingWave.stationary_divergence_mild_identity
        p hTW hbound hreg hq hD hFD hR
        hUd hUdd hUddcont hflux hfluxd hflux_has hfluxd_cont
        hreact hreact_cont hgrad_int_x (x := x)
  have hxd : U (x + d) = H₀ (x + d) +
      (-p.χ) * (∫ r in (0 : ℝ)..q, G r (x + d)) +
      ∫ r in (0 : ℝ)..q, Q r (x + d) := by
    simpa [H₀, G, Q, Flux, React] using
      IsTravelingWave.stationary_divergence_mild_identity
        p hTW hbound hreg hq hD hFD hR
        hUd hUdd hUddcont hflux hfluxd hflux_has hfluxd_cont
        hreact hreact_cont hgrad_int_xd (x := x + d)
  have hUbound : ∀ y, |U y| ≤ MChi p := by
    intro y
    rw [abs_of_pos (hbound.pos y)]
    exact hbound.le_MChi y
  let UBUC : WholeLineBUC := wholeLineBUCOfUniformBound U
    (travelingWave_U_uniformContinuous hTW hreg.U_cont) (MChi p) hUbound
  have hhom : spatialDifferenceQuotient d H₀ x =
      movingFrameHeatOp c q (spatialDifferenceQuotient d U) x := by
    exact spatialDifferenceQuotient_movingFrameHeatOp hq c d UBUC x
  have hFluxDiff : Differentiable ℝ Flux := by
    intro y
    exact (hflux_has y).differentiableAt
  have hFluxNN : ∀ y, ‖deriv Flux y‖₊ ≤ ⟨FD, hFD⟩ := by
    intro y
    apply NNReal.coe_le_coe.mp
    exact hfluxd y
  have hFluxUC : UniformContinuous Flux :=
    (lipschitzWith_of_nnnorm_deriv_le hFluxDiff hFluxNN).uniformContinuous
  let FBUC : WholeLineBUC := wholeLineBUCOfUniformBound Flux hFluxUC F (by
    intro y
    exact hflux y)
  have hGdq₀ : spatialDifferenceQuotient d
        (fun y => ∫ r in (0 : ℝ)..q, G r y) x =
      ∫ r in (0 : ℝ)..q, spatialDifferenceQuotient d (G r) x :=
    spatialDifferenceQuotient_intervalIntegral hgrad_int_x hgrad_int_xd
  have hGcomm :
      (∫ r in (0 : ℝ)..q, spatialDifferenceQuotient d (G r) x) =
        ∫ r in (0 : ℝ)..q,
          movingFrameHeatGradOp c r
            (spatialDifferenceQuotient d Flux) x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume 0] with r hr0 hr
    rw [Set.uIoc_of_le hq.le] at hr
    have hrpos : 0 < r := hr.1
    exact spatialDifferenceQuotient_movingFrameHeatGradOp
              hrpos c d FBUC x
  have hGdq : spatialDifferenceQuotient d
        (fun y => ∫ r in (0 : ℝ)..q, G r y) x =
      ∫ r in (0 : ℝ)..q,
        movingFrameHeatGradOp c r
          (spatialDifferenceQuotient d Flux) x :=
    hGdq₀.trans hGcomm
  have hM : 0 ≤ MChi p :=
    (hbound.pos 0).le.trans (hbound.le_MChi 0)
  have hUmem : ∀ y, U y ∈ Set.Icc (0 : ℝ) (MChi p) := fun y =>
    ⟨(hbound.pos y).le, hbound.le_MChi y⟩
  let RBUC : WholeLineBUC :=
    wholeLineCauchyTruncatedReactionBUC p (MChi p) hM UBUC
  have hRBUC (y : ℝ) : (RBUC : ℝ → ℝ) y = React y := by
    change wholeLineCauchyTruncatedReaction p (MChi p) U y = React y
    rw [wholeLineCauchyTruncatedReaction_eq_of_mem_Icc p hM hUmem]
  have hQx : IntervalIntegrable (fun r => Q r x) volume 0 q := by
    exact wholeLineCauchyMovingHeatOp_intervalIntegrable
              hq hR hreact_cont hreact (x := x)
  have hQxd : IntervalIntegrable (fun r => Q r (x + d)) volume 0 q := by
    exact wholeLineCauchyMovingHeatOp_intervalIntegrable
              hq hR hreact_cont hreact (x := x + d)
  have hQdq₀ : spatialDifferenceQuotient d
        (fun y => ∫ r in (0 : ℝ)..q, Q r y) x =
      ∫ r in (0 : ℝ)..q, spatialDifferenceQuotient d (Q r) x :=
    spatialDifferenceQuotient_intervalIntegral hQx hQxd
  have hQcomm :
      (∫ r in (0 : ℝ)..q, spatialDifferenceQuotient d (Q r) x) =
        ∫ r in (0 : ℝ)..q,
          movingFrameHeatOp c r
            (spatialDifferenceQuotient d React) x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume 0] with r hr0 hr
    rw [Set.uIoc_of_le hq.le] at hr
    have hrpos : 0 < r := hr.1
    have hcomm := spatialDifferenceQuotient_movingFrameHeatOp
      hrpos c d RBUC x
    have hRfun : (RBUC : ℝ → ℝ) = React := funext hRBUC
    rw [hRfun] at hcomm
    simpa only [Q] using hcomm
  have hQdq : spatialDifferenceQuotient d
        (fun y => ∫ r in (0 : ℝ)..q, Q r y) x =
      ∫ r in (0 : ℝ)..q,
        movingFrameHeatOp c r
          (spatialDifferenceQuotient d React) x :=
    hQdq₀.trans hQcomm
  calc
    spatialDifferenceQuotient d U x =
        spatialDifferenceQuotient d (fun y =>
          H₀ y + (-p.χ) * (∫ r in (0 : ℝ)..q, G r y) +
            ∫ r in (0 : ℝ)..q, Q r y) x := by
      unfold spatialDifferenceQuotient
      rw [hx, hxd]
    _ = spatialDifferenceQuotient d H₀ x +
        (-p.χ) * spatialDifferenceQuotient d
          (fun y => ∫ r in (0 : ℝ)..q, G r y) x +
        spatialDifferenceQuotient d
          (fun y => ∫ r in (0 : ℝ)..q, Q r y) x := by
      unfold spatialDifferenceQuotient
      ring
    _ = _ := by
      rw [hhom, hGdq, hQdq]
