-- Prove2me | solution 1 for Chemotaxis.Paper2.intervalFullDuhamel_secondDeriv_jointContinuousOn_of_positiveStripHolder
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:29:51.130647+00:00
-- url     : https://prove2.me/submissions/6fa0ec24-182c-4964-afcb-b3cee5d07105

import Definitions.hex_1c.hex_d3.Def_Chemotaxis_PDE_Interval_FullKernelCosineExpansion
import Definitions.hex_e8.hex_46.Def_Chemotaxis_PDE_Interval_IntervalSemigroupNeumann
import Definitions.hex_d1.hex_e2.Def_Chemotaxis_Paper2_IntervalFullDuhamelSpatialC2
import Definitions.hex_f8.hex_cd.Def_Chemotaxis_Paper2_IntervalMildPicardRegularity
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open MeasureTheory Filter Topology
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue unitIntervalCosineHeatSecondPointWeight)
open Chemotaxis.IntervalDuhamelClosedC2 (cosineCoeffSeries_contDiff_two cosineCoeffSeries_deriv2_eq
  cosineCoeffSeries_grad_hasDerivAt unitIntervalCosineHeatValue_spatial_second_deriv
  unitIntervalCosineHeatSecondPointWeight_eq_neg_eigenvalue_mul)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.FullKernelCosineExpansion (intervalFullSemigroupOperator_eq_cosineHeatValue_Icc)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
noncomputable section
namespace Chemotaxis.Paper2
/-- The propagator's second `x`-derivative equals the spectral second value on the
OPEN interval, via an open-neighbourhood `deriv`-congruence: `S(σ)h` and the
cosine heat value agree on the open `Ioo 0 1` (`…_eq_cosineHeatValue_Icc`), hence so
do their first derivatives near each interior point, hence the second derivatives at
each interior point coincide.  The spectral side is then `unitIntervalCosineHeatSecondValue`
(`unitIntervalCosineHeatValue_spatial_second_deriv`). -/
theorem intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo
    {σ : ℝ} (hσ : 0 < σ) {h : ℝ → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ n, |cosineCoeffs h n| ≤ M) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun z : ℝ => deriv (fun w : ℝ => intervalFullSemigroupOperator σ h w) z) x
      = unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) x := by
  -- The two functions agree on the open set `Ioo 0 1`.
  have hEqOn : Set.EqOn (fun w : ℝ => intervalFullSemigroupOperator σ h w)
      (fun w : ℝ => unitIntervalCosineHeatValue σ (cosineCoeffs h) w) (Set.Ioo (0:ℝ) 1) :=
    fun w hw => intervalFullSemigroupOperator_eq_cosineHeatValue_Icc hσ hh hM
      (Set.Ioo_subset_Icc_self hw)
  -- first derivatives agree near every interior point.
  have hderiv1 : Set.EqOn
      (deriv (fun w : ℝ => intervalFullSemigroupOperator σ h w))
      (deriv (fun w : ℝ => unitIntervalCosineHeatValue σ (cosineCoeffs h) w))
      (Set.Ioo (0:ℝ) 1) := by
    intro y hy
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (IsOpen.mem_nhds isOpen_Ioo hy) hEqOn)
  -- second derivatives at `x` coincide.
  have hstep : deriv (fun z : ℝ => deriv (fun w : ℝ => intervalFullSemigroupOperator σ h w) z) x
      = deriv (fun z : ℝ => deriv (fun w : ℝ => unitIntervalCosineHeatValue σ (cosineCoeffs h) w) z)
          x :=
    Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (IsOpen.mem_nhds isOpen_Ioo hx) hderiv1)
  rw [hstep, unitIntervalCosineHeatValue_spatial_second_deriv hσ hM]
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.FullKernelCosineExpansion
open MeasureTheory
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator weightedHeatHessConst weightedHeatHessConst_nonneg
  cosineCoeffs)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue unitIntervalCosineHeatSecondValue_continuous)
open Chemotaxis.Paper2 (intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded)
namespace Chemotaxis.Paper2
/-- The propagator's second `x`-derivative `∂ₓₓS(σ)h`, written as the spectral second
value `unitIntervalCosineHeatSecondValue σ ĥ` — a globally `C²` cosine series, hence
CONTINUOUS on all of `ℝ` (incl. the endpoints `0,1`).  On the OPEN interior the two
agree (`intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo`); this spectral
form is the endpoint-robust representative used to close the `Icc` estimate. -/
theorem neumannHeatSecondValue_continuous {σ : ℝ} (hσ : 0 < σ) {h : ℝ → ℝ}
    {M : ℝ} (hM : ∀ n, |cosineCoeffs h n| ≤ M) :
    Continuous (fun x : ℝ => unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) x) :=
  unitIntervalCosineHeatSecondValue_continuous hσ hM
/-- The literal second derivative of the propagator equals the spectral second value
on the closed interval. -/
theorem intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc
    {σ : ℝ} (hσ : 0 < σ) {h : ℝ → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ n, |cosineCoeffs h n| ≤ M) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv (fun z : ℝ => deriv
        (fun w : ℝ => intervalFullSemigroupOperator σ h w) z) x
      = unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) x := by
  set S : ℝ → ℝ := fun w => intervalFullSemigroupOperator σ h w with hS
  set F : ℝ → ℝ := fun w => unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) w with hF
  have hS2 : ContDiff ℝ 2 S := by
    rw [hS]
    exact intervalFullSemigroupOperator_contDiff_two_of_bounded_coefficients
      hσ hh hM
  have hSderiv : ContDiff ℝ 1 (deriv S) := by
    simpa using (hS2.deriv' : ContDiff ℝ 1 (deriv S))
  have hLcont : Continuous (fun w : ℝ => deriv (fun z : ℝ => deriv S z) w) :=
    hSderiv.continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  have hFcont : Continuous F := by
    rw [hF]
    exact neumannHeatSecondValue_continuous hσ hM
  have hEqOn : Set.EqOn
      (fun w : ℝ => deriv (fun z : ℝ => deriv S z) w) F
      (Set.Ioo (0 : ℝ) 1) := by
    intro y hy
    rw [hS, hF]
    exact intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo hσ hh hM hy
  have hclos := hEqOn.closure hLcont hFcont
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hclos
  simpa [hS, hF] using hclos hx
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalGradientDuhamelMap (chemFluxLifted logisticLifted)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue)
/-- Away from zero lag, the literal Hessian of a fixed full-semigroup slice
is jointly continuous in lag and closed physical space. -/
theorem intervalFullSemigroupOperator_secondDeriv_jointContinuousOn_Ioi_Icc
    {h : ℝ → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ n, |cosineCoeffs h n| ≤ M) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator q.1 h z) y) q.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hspec :=
    Chemotaxis.IntervalSemigroupNeumann.unitIntervalCosineHeatSecondValue_continuousOn_Ioi_prod
      hM
  refine (hspec.mono (Set.prod_mono (fun _ hq ↦ hq) (fun _ _ ↦ Set.mem_univ _))).congr ?_
  intro q hq
  exact intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc
    hq.1 hh hM hq.2
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_secondDeriv_Linfty_pointwise_inv_t) in
/-- A full-semigroup Hessian history cut off strictly before the target time
is jointly continuous in target time and interior space.  The positive lag
gap supplies one constant dominator; no time regularity of the source is
used. -/
theorem intervalFullDuhamel_fixedHistory_secondDeriv_continuousWithinAt_joint
    {a t x CQ : ℝ} (ha0 : 0 ≤ a) (hat : a < t)
    {F : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ s, Continuous (F s))
    (hF_int : ∀ s, Integrable (F s) (intervalMeasure 1))
    (hF_bound : ∀ s y, |F s y| ≤ CQ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousWithinAt
      (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..a, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator (q.1 - s) (F s) z) y) q.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1)
      (t, x) := by
  let d : ℝ := (t - a) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  let c : ℝ := a + d
  have hct : c < t := by dsimp [c, d]; linarith
  let Cmix : ℝ := 5 * Real.sqrt 2 / 2
  let B : ℝ := Cmix * d ^ (-(1 : ℝ)) * CQ
  let S : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1
  have hnear0 : Set.Ioi c ×ˢ Set.univ ∈ nhds (t, x) :=
    prod_mem_nhds (Ioi_mem_nhds hct) univ_mem
  have hnear : Set.Ioi c ×ˢ Set.univ ∈ nhdsWithin (t, x) S :=
    Filter.mem_inf_of_left hnear0
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (s := S)
    (bound := fun _ : ℝ ↦ B) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hnear, self_mem_nhdsWithin] with q hq hqS
    have hqc : c < q.1 := hq.1
    have hqa : a < q.1 := by
      dsimp [c] at hqc
      linarith [hd]
    have hq0 : 0 < q.1 := lt_of_le_of_lt ha0 hqa
    have hF_ae : AEStronglyMeasurable (Function.uncurry F)
        ((volume.restrict (Set.uIoc (0 : ℝ) q.1)).prod (intervalMeasure 1)) :=
      hF_meas.aestronglyMeasurable
    have hm :=
      intervalFullSemigroupOperator_s_dependent_secondDeriv_aestronglyMeasurable_xZero
        hq0 hF_ae hF_int hF_bound q.2
    have hsub : Set.uIoc (0 : ℝ) a ⊆ Set.uIoc (0 : ℝ) q.1 := by
      rw [Set.uIoc_of_le ha0, Set.uIoc_of_le hq0.le]
      exact Set.Ioc_subset_Ioc le_rfl hqa.le
    exact hm.mono_measure (Measure.restrict_mono hsub le_rfl)
  · filter_upwards [hnear, self_mem_nhdsWithin] with q hq hqS
    filter_upwards with s hs
    rw [Set.uIoc_of_le ha0] at hs
    have hqc : c < q.1 := hq.1
    dsimp [c] at hqc
    have hlag : 0 < q.1 - s := by
      linarith [hd, hs.2, hqc]
    have hdlag : d ≤ q.1 - s := by
      linarith [hs.2, hqc]
    have hp : (q.1 - s) ^ (-(1 : ℝ)) ≤ d ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hd hdlag (by norm_num)
    have hraw :=
      intervalFullSemigroupOperator_secondDeriv_Linfty_pointwise_inv_t
        hlag (hF_int s).aestronglyMeasurable (hF_bound s) q.2
    rw [Real.norm_eq_abs]
    exact hraw.trans (by
      dsimp [B, Cmix]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (by positivity))
        ((abs_nonneg (F s 0)).trans (hF_bound s 0)))
  · filter_upwards with s hs
    rw [Set.uIoc_of_le ha0] at hs
    have hlag : 0 < t - s := by linarith [hs.2, hat]
    have hbase :=
      intervalFullSemigroupOperator_secondDeriv_jointContinuousOn_Ioi_Icc
        (hF_cont s)
        (Chemotaxis.IntervalMildPicardRegularity.cosineCoeffs_abs_le_of_continuous_bounded
          (hF_cont s).continuousOn
          ((abs_nonneg (F s 0)).trans (hF_bound s 0))
          (fun y _hy ↦ hF_bound s y))
    let L : Set (ℝ × ℝ) := Set.Ioi s ×ˢ Set.Icc (0 : ℝ) 1
    have hcomp : ContinuousOn
        (fun q : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
          (fun z : ℝ ↦ intervalFullSemigroupOperator (q.1 - s) (F s) z) y) q.2)
        L := by
      apply hbase.comp
        (by fun_prop : Continuous (fun q : ℝ × ℝ ↦ (q.1 - s, q.2))).continuousOn
      intro q hq
      have hmapmem : (q.1 - s, q.2) ∈
          Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1 := by
        change 0 < q.1 - s ∧ q.2 ∈ Set.Icc (0 : ℝ) 1
        exact ⟨sub_pos.mpr hq.1, hq.2⟩
      exact hmapmem
    have hst : s < t := hs.2.trans_lt hat
    have hmemL : (t, x) ∈ L := by
      change s < t ∧ x ∈ Set.Icc (0 : ℝ) 1
      exact ⟨hst, hx⟩
    have hopen : Set.Ioi s ×ˢ Set.univ ∈ nhds (t, x) :=
      prod_mem_nhds (Ioi_mem_nhds hst) univ_mem
    have hlocal : L ∈ nhdsWithin (t, x) S := by
      have hinter := Filter.inter_mem (Filter.mem_inf_of_left hopen)
        (self_mem_nhdsWithin (a := (t, x)) (s := S))
      refine Filter.mem_of_superset hinter ?_
      intro q hq
      exact ⟨hq.1.1, hq.2.2⟩
    exact (hcomp.continuousWithinAt hmemL).mono_of_mem_nhdsWithin hlocal
/-- Evaluation of the cancellative Hessian time weight on an arbitrary
terminal subinterval. -/
theorem integral_sub_rpow_hessian_from
    {a t theta : ℝ} (hat : a ≤ t) (htheta0 : 0 < theta) :
    (∫ s in a..t, (t - s) ^ (-1 + theta / 2 : ℝ)) =
      (t - a) ^ (theta / 2 : ℝ) / (theta / 2) := by
  have hshift := intervalIntegral.integral_comp_add_right
    (f := fun s : ℝ ↦ (t - s) ^ (-1 + theta / 2 : ℝ))
    (a := (0 : ℝ)) (b := t - a) a
  have heq : (fun r : ℝ ↦ (t - (r + a)) ^ (-1 + theta / 2 : ℝ)) =
      fun r : ℝ ↦ ((t - a) - r) ^ (-1 + theta / 2 : ℝ) := by
    funext r
    congr 1
    ring
  have hbase :=
    Chemotaxis.IntervalNeumannFullKernel.integral_sub_rpow_hessian
      (t := t - a) (sub_nonneg.mpr hat) htheta0
  rw [heq] at hshift
  simpa using hshift.symm.trans hbase
/-- Uniform-in-space bound for a short terminal full-Hessian history.  Only
the interior spatial Holder modulus of the source is used. -/
theorem intervalFullDuhamel_secondDeriv_tail_abs_le
    {a t theta CQ HQ : ℝ} (ha0 : 0 ≤ a) (hat : a ≤ t)
    (htheta0 : 0 < theta) (htheta1 : theta < 1) (hHQ : 0 ≤ HQ)
    {F : ℝ → ℝ → ℝ}
    (hF_int : ∀ s, Integrable (F s) (intervalMeasure 1))
    (hF_bound : ∀ s y, |F s y| ≤ CQ)
    (hF_holder : ∀ s, a < s → s < t →
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ q ∈ Set.Ioo (0 : ℝ) 1,
        |F s p - F s q| ≤ HQ * |p - q| ^ theta)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable
      (fun s ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x)
      volume a t →
    |∫ s in a..t, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x| ≤
      (Chemotaxis.IntervalNeumannFullKernel.weightedHeatHessConst theta * HQ) *
        ((t - a) ^ (theta / 2 : ℝ) / (theta / 2)) := by
  intro h2_int
  rcases eq_or_lt_of_le hat with rfl | hatlt
  · have hhalf_ne : (theta / 2 : ℝ) ≠ 0 := by linarith
    simp [Real.zero_rpow hhalf_ne]
  let Ctheta : ℝ :=
    Chemotaxis.IntervalNeumannFullKernel.weightedHeatHessConst theta * HQ
  let g : ℝ → ℝ := fun s ↦
    Ctheta * (t - s) ^ (-1 + theta / 2 : ℝ)
  have ht0 : 0 < t := lt_of_le_of_lt ha0 hatlt
  have hg_int : IntervalIntegrable g volume a t := by
    have hbase :=
      (Chemotaxis.IntervalNeumannFullKernel.intervalIntegrable_sub_rpow_hessian
        (t := t) htheta0).const_mul Ctheta
    exact hbase.mono_set (by
      rw [Set.uIcc_of_le hat, Set.uIcc_of_le ht0.le]
      exact Set.Icc_subset_Icc ha0 le_rfl)
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact Real.volume_singleton
  have hpt : ∀ᵐ s : ℝ ∂volume, s ∈ Set.Ioc a t →
      ‖deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x‖ ≤ g s := by
    filter_upwards [hne] with s hst_ne hs
    have hst : s < t := lt_of_le_of_ne hs.2 hst_ne
    have hlag : 0 < t - s := sub_pos.mpr hst
    rw [Real.norm_eq_abs]
    dsimp [g, Ctheta]
    have hraw := intervalFullSemigroupOperator_secondDeriv_abs_le_of_interior_holder_Icc
      hlag htheta0 htheta1 (hF_int s) (hF_bound s) hHQ
        (hF_holder s hs.1 hst) hx
    convert hraw using 1; ring
  have hne_a : ∀ᵐ s : ℝ ∂volume, s ≠ a := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact Real.volume_singleton
  have hmono_ae :
      (fun s ↦ |deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x|)
      ≤ᵐ[volume.restrict (Set.Icc a t)] g := by
    change ∀ᵐ s : ℝ ∂(volume.restrict (Set.Icc a t)),
      |deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x| ≤ g s
    refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
    filter_upwards [hpt, hne_a] with s hpt_s hsa hs
    have hsIoc : s ∈ Set.Ioc a t :=
      ⟨lt_of_le_of_ne hs.1 (Ne.symm hsa), hs.2⟩
    simpa [Real.norm_eq_abs] using hpt_s hsIoc
  have habs := intervalIntegral.abs_integral_le_integral_abs
    (μ := volume)
    (f := fun s ↦ deriv (fun y : ℝ ↦ deriv
      (fun z : ℝ ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x)
    hat
  have hmono := intervalIntegral.integral_mono_ae_restrict
    hat h2_int.abs hg_int hmono_ae
  calc
    |∫ s in a..t, deriv (fun y : ℝ ↦ deriv
          (fun z : ℝ ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x|
        ≤ ∫ s in a..t, |deriv (fun y : ℝ ↦ deriv
          (fun z : ℝ ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x| := habs
    _ ≤ ∫ s in a..t, g s := hmono
    _ = Ctheta * ((t - a) ^ (theta / 2 : ℝ) / (theta / 2)) := by
      rw [show (fun s : ℝ ↦ g s) =
          fun s : ℝ ↦ Ctheta * (t - s) ^ (-1 + theta / 2 : ℝ) by rfl,
        intervalIntegral.integral_const_mul,
        integral_sub_rpow_hessian_from hat htheta0]
    _ = (Chemotaxis.IntervalNeumannFullKernel.weightedHeatHessConst theta * HQ) *
          ((t - a) ^ (theta / 2 : ℝ) / (theta / 2)) := by rfl
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_secondDeriv_Linfty_pointwise_inv_t) in
/-- Integrability of a nonsingular full-Hessian history ending before the
target time. -/
theorem intervalFullDuhamel_fixedHistory_secondDeriv_intervalIntegrable
    {a t CQ : ℝ} (ha0 : 0 ≤ a) (hat : a < t)
    {F : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_int : ∀ s, Integrable (F s) (intervalMeasure 1))
    (hF_bound : ∀ s y, |F s y| ≤ CQ) (x : ℝ) :
    IntervalIntegrable
      (fun s : ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x)
      volume 0 a := by
  have ht0 : 0 < t := lt_of_le_of_lt ha0 hat
  have hF_ae : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod (intervalMeasure 1)) :=
    hF_meas.aestronglyMeasurable
  have hmeas_full :=
    intervalFullSemigroupOperator_s_dependent_secondDeriv_aestronglyMeasurable_xZero
      ht0 hF_ae hF_int hF_bound x
  have hsub : Set.uIoc (0 : ℝ) a ⊆ Set.uIoc (0 : ℝ) t := by
    rw [Set.uIoc_of_le ha0, Set.uIoc_of_le ht0.le]
    exact Set.Ioc_subset_Ioc le_rfl hat.le
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x)
      (volume.restrict (Set.uIoc (0 : ℝ) a)) :=
    hmeas_full.mono_measure (Measure.restrict_mono hsub le_rfl)
  let Cmix : ℝ := 5 * Real.sqrt 2 / 2
  let B : ℝ := Cmix * (t - a) ^ (-(1 : ℝ)) * CQ
  refine IntervalIntegrable.mono_fun'
    (f := fun s : ℝ ↦ deriv (fun y : ℝ ↦ deriv
      (fun z : ℝ ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x)
    (g := fun _ : ℝ ↦ B) intervalIntegrable_const hmeas ?_
  refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
  filter_upwards with s hs
  rw [Set.uIoc_of_le ha0] at hs
  have hlag : 0 < t - s := by linarith [hs.2, hat]
  have hbase : t - a ≤ t - s := by linarith [hs.2]
  have hp : (t - s) ^ (-(1 : ℝ)) ≤ (t - a) ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hat) hbase (by norm_num)
  have hraw :=
    intervalFullSemigroupOperator_secondDeriv_Linfty_pointwise_inv_t
      hlag (hF_int s).aestronglyMeasurable (hF_bound s) x
  rw [Real.norm_eq_abs]
  exact hraw.trans (by
    dsimp [B, Cmix]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (by positivity))
      ((abs_nonneg (F s 0)).trans (hF_bound s 0)))
/-- Integrability of a terminal full-Hessian history under the same
cancellative Holder estimate used by the tail bound. -/
theorem intervalFullDuhamel_secondDeriv_tail_intervalIntegrable
    {a t theta CQ HQ : ℝ} (ha0 : 0 ≤ a) (hat : a < t)
    (htheta0 : 0 < theta) (htheta1 : theta < 1) (hHQ : 0 ≤ HQ)
    {F : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_int : ∀ s, Integrable (F s) (intervalMeasure 1))
    (hF_bound : ∀ s y, |F s y| ≤ CQ)
    (hF_holder : ∀ s, a < s → s < t →
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ q ∈ Set.Ioo (0 : ℝ) 1,
        |F s p - F s q| ≤ HQ * |p - q| ^ theta)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable
      (fun s : ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x)
      volume a t := by
  have ht0 : 0 < t := lt_of_le_of_lt ha0 hat
  have hF_ae : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod (intervalMeasure 1)) :=
    hF_meas.aestronglyMeasurable
  have hmeas_full :=
    intervalFullSemigroupOperator_s_dependent_secondDeriv_aestronglyMeasurable_xZero
      ht0 hF_ae hF_int hF_bound x
  have hsub : Set.uIoc a t ⊆ Set.uIoc (0 : ℝ) t := by
    rw [Set.uIoc_of_le hat.le, Set.uIoc_of_le ht0.le]
    exact Set.Ioc_subset_Ioc ha0 le_rfl
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x)
      (volume.restrict (Set.uIoc a t)) :=
    hmeas_full.mono_measure (Measure.restrict_mono hsub le_rfl)
  let Ctheta : ℝ :=
    Chemotaxis.IntervalNeumannFullKernel.weightedHeatHessConst theta * HQ
  let g : ℝ → ℝ := fun s ↦ Ctheta * (t - s) ^ (-1 + theta / 2 : ℝ)
  have hg_int : IntervalIntegrable g volume a t := by
    have hbase :=
      (Chemotaxis.IntervalNeumannFullKernel.intervalIntegrable_sub_rpow_hessian
        (t := t) htheta0).const_mul Ctheta
    exact hbase.mono_set (by
      rw [Set.uIcc_of_le hat.le, Set.uIcc_of_le ht0.le]
      exact Set.Icc_subset_Icc ha0 le_rfl)
  refine IntervalIntegrable.mono_fun'
    (f := fun s : ℝ ↦ deriv (fun y : ℝ ↦ deriv
      (fun z : ℝ ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x)
    (g := g) hg_int hmeas ?_
  refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact Real.volume_singleton
  filter_upwards [hne] with s hst_ne hs
  rw [Set.uIoc_of_le hat.le] at hs
  have hst : s < t := lt_of_le_of_ne hs.2 hst_ne
  have hlag : 0 < t - s := sub_pos.mpr hst
  rw [Real.norm_eq_abs]
  dsimp [g, Ctheta]
  have hraw := intervalFullSemigroupOperator_secondDeriv_abs_le_of_interior_holder_Icc
    hlag htheta0 htheta1 (hF_int s) (hF_bound s) hHQ
      (hF_holder s hs.1 hst) hx
  convert hraw using 1; ring
/-- The integrated cancellative power law can be made uniformly small by
making the terminal interval short. -/
theorem exists_delta_weighted_hessian_tail_small
    {theta C eps : ℝ} (htheta0 : 0 < theta) (hC : 0 ≤ C)
    (heps : 0 < eps) :
    ∃ delta > 0, ∀ h, 0 < h → h < delta →
      C * (h ^ (theta / 2 : ℝ) / (theta / 2)) < eps := by
  let phi : ℝ → ℝ := fun h ↦
    C * (h ^ (theta / 2 : ℝ) / (theta / 2))
  have hp : 0 < theta / 2 := by linarith
  have hphi : ContinuousAt phi 0 := by
    dsimp [phi]
    exact continuousAt_const.mul
      ((continuousAt_id.rpow_const (Or.inr hp.le)).div_const (theta / 2))
  have hphi0 : phi 0 = 0 := by
    dsimp [phi]
    rw [Real.zero_rpow hp.ne']
    ring
  rw [Metric.continuousAt_iff] at hphi
  obtain ⟨delta, hdelta, hsmall⟩ := hphi eps heps
  refine ⟨delta, hdelta, ?_⟩
  intro h hh hhd
  have hdist : dist h (0 : ℝ) < delta := by
    simpa [Real.dist_eq, abs_of_pos hh] using hhd
  have hout := hsmall hdist
  have hphi_nonneg : 0 ≤ phi h := by
    dsimp [phi]
    exact mul_nonneg hC
      (div_nonneg (Real.rpow_nonneg hh.le _) hp.le)
  simpa [hphi0, Real.dist_eq, abs_of_nonneg hphi_nonneg] using hout
end Chemotaxis.Paper2
end
end

open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
open Chemotaxis
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalGradientDuhamelMap (chemFluxLifted logisticLifted)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue)

theorem solution
    {T CQ : ℝ} (hT : 0 < T) {F : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ s, Continuous (F s))
    (hF_int : ∀ s, Integrable (F s) (intervalMeasure 1))
    (hF_bound : ∀ s y, |F s y| ≤ CQ)
    (hF_holder : ∀ tau, 0 < tau →
      ∃ theta HQ : ℝ, 0 < theta ∧ theta < 1 ∧ 0 ≤ HQ ∧
        ∀ s, tau ≤ s → s ≤ T →
          ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ q ∈ Set.Ioo (0 : ℝ) 1,
            |F s p - F s q| ≤ HQ * |p - q| ^ theta) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.1, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator (q.1 - s) (F s) z) y) q.2)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have _ := hT
  intro q hq
  rcases q with ⟨t, x⟩
  have ht : 0 < t := hq.1.1
  have htT : t < T := hq.1.2
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := hq.2
  let tau : ℝ := t / 4
  have htau : 0 < tau := by dsimp [tau]; positivity
  obtain ⟨theta, HQ, htheta0, htheta1, hHQ, hholder⟩ :=
    hF_holder tau htau
  let Ctail : ℝ :=
    Chemotaxis.IntervalNeumannFullKernel.weightedHeatHessConst theta * HQ
  have hCtail : 0 ≤ Ctail := by
    dsimp [Ctail]
    exact mul_nonneg
      (Chemotaxis.IntervalNeumannFullKernel.weightedHeatHessConst_nonneg theta) hHQ
  rw [Metric.continuousWithinAt_iff]
  intro eps heps
  have heps3 : 0 < eps / 3 := by linarith
  obtain ⟨deltaTail, hdeltaTail, htailSmall⟩ :=
    exists_delta_weighted_hessian_tail_small htheta0 hCtail heps3
  let ell : ℝ := min (t / 4) (deltaTail / 4)
  have hell : 0 < ell := by
    dsimp [ell]
    exact lt_min (by positivity) (by positivity)
  have hell_t : ell ≤ t / 4 := min_le_left _ _
  have hell_delta : ell ≤ deltaTail / 4 := min_le_right _ _
  let a : ℝ := t - ell
  have ha0 : 0 ≤ a := by
    dsimp [a]
    linarith [hell_t, ht]
  have hat : a < t := by dsimp [a]; linarith
  have htau_a : tau ≤ a := by
    dsimp [tau, a]
    linarith [hell_t, ht]
  have hholder_t : ∀ s, a < s → s < t →
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        |F s p - F s z| ≤ HQ * |p - z| ^ theta := by
    intro s has hst p hp z hz
    exact hholder s (htau_a.trans (le_of_lt has))
      (le_of_lt (hst.trans htT)) p hp z hz
  have hOldCont :=
    intervalFullDuhamel_fixedHistory_secondDeriv_continuousWithinAt_joint
      ha0 hat hF_meas hF_cont hF_int hF_bound hx
  let S : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1
  have hOldContS : ContinuousWithinAt
      (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..a, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator (q.1 - s) (F s) z) y) q.2)
      S (t, x) := by
    exact hOldCont.mono (Set.prod_mono Set.Ioo_subset_Ioi_self (fun _ hz ↦ hz))
  rw [Metric.continuousWithinAt_iff] at hOldContS
  obtain ⟨deltaOld, hdeltaOld, hOldSmall⟩ := hOldContS (eps / 3) heps3
  refine ⟨min deltaOld ell, lt_min hdeltaOld hell, ?_⟩
  intro z hzS hzdist
  have hzdist_old : dist z (t, x) < deltaOld :=
    hzdist.trans_le (min_le_left _ _)
  have hzdist_ell : dist z (t, x) < ell :=
    hzdist.trans_le (min_le_right _ _)
  have hztime_dist : dist z.1 t < ell := by
    calc
      dist z.1 t ≤ dist z (t, x) := by
        rw [Prod.dist_eq]
        exact le_max_left _ _
      _ < ell := hzdist_ell
  rw [Real.dist_eq] at hztime_dist
  have hztime_abs := abs_lt.mp hztime_dist
  have haz : a < z.1 := by
    dsimp [a]
    linarith
  have hzlen_pos : 0 < z.1 - a := sub_pos.mpr haz
  have hzlen_delta : z.1 - a < deltaTail := by
    dsimp [a]
    have hell2 : 2 * ell ≤ deltaTail / 2 := by linarith [hell_delta]
    linarith [hztime_abs.2, hdeltaTail]
  have htlen_pos : 0 < t - a := sub_pos.mpr hat
  have htlen_delta : t - a < deltaTail := by
    dsimp [a]
    linarith [hell_delta, hdeltaTail]
  have hholder_z : ∀ s, a < s → s < z.1 →
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ w ∈ Set.Ioo (0 : ℝ) 1,
        |F s p - F s w| ≤ HQ * |p - w| ^ theta := by
    intro s has hsz p hp w hw
    exact hholder s (htau_a.trans (le_of_lt has))
      (le_of_lt (hsz.trans hzS.1.2)) p hp w hw
  have hOldInt_z :=
    intervalFullDuhamel_fixedHistory_secondDeriv_intervalIntegrable
      ha0 haz hF_meas hF_int hF_bound z.2
  have hTailInt_z :=
    intervalFullDuhamel_secondDeriv_tail_intervalIntegrable
      ha0 haz htheta0 htheta1 hHQ hF_meas hF_int hF_bound hholder_z hzS.2
  have hOldInt_t :=
    intervalFullDuhamel_fixedHistory_secondDeriv_intervalIntegrable
      ha0 hat hF_meas hF_int hF_bound x
  have hTailInt_t :=
    intervalFullDuhamel_secondDeriv_tail_intervalIntegrable
      ha0 hat htheta0 htheta1 hHQ hF_meas hF_int hF_bound hholder_t hx
  have hTail_z := intervalFullDuhamel_secondDeriv_tail_abs_le
    ha0 haz.le htheta0 htheta1 hHQ hF_int hF_bound hholder_z hzS.2 hTailInt_z
  have hTail_t := intervalFullDuhamel_secondDeriv_tail_abs_le
    ha0 hat.le htheta0 htheta1 hHQ hF_int hF_bound hholder_t hx hTailInt_t
  have hTail_z_small :
      |∫ s in a..z.1, deriv (fun y : ℝ ↦ deriv
        (fun w : ℝ ↦ intervalFullSemigroupOperator (z.1 - s) (F s) w) y) z.2| <
        eps / 3 :=
    hTail_z.trans_lt (by
      simpa [Ctail] using htailSmall (z.1 - a) hzlen_pos hzlen_delta)
  have hTail_t_small :
      |∫ s in a..t, deriv (fun y : ℝ ↦ deriv
        (fun w : ℝ ↦ intervalFullSemigroupOperator (t - s) (F s) w) y) x| <
        eps / 3 :=
    hTail_t.trans_lt (by
      simpa [Ctail] using htailSmall (t - a) htlen_pos htlen_delta)
  have hOld_small := hOldSmall hzS hzdist_old
  have hSplit_z :
      (∫ s in (0 : ℝ)..a, deriv (fun y : ℝ ↦ deriv
          (fun w : ℝ ↦ intervalFullSemigroupOperator (z.1 - s) (F s) w) y) z.2) +
        ∫ s in a..z.1, deriv (fun y : ℝ ↦ deriv
          (fun w : ℝ ↦ intervalFullSemigroupOperator (z.1 - s) (F s) w) y) z.2 =
        ∫ s in (0 : ℝ)..z.1, deriv (fun y : ℝ ↦ deriv
          (fun w : ℝ ↦ intervalFullSemigroupOperator (z.1 - s) (F s) w) y) z.2 :=
    intervalIntegral.integral_add_adjacent_intervals hOldInt_z hTailInt_z
  have hSplit_t :
      (∫ s in (0 : ℝ)..a, deriv (fun y : ℝ ↦ deriv
          (fun w : ℝ ↦ intervalFullSemigroupOperator (t - s) (F s) w) y) x) +
        ∫ s in a..t, deriv (fun y : ℝ ↦ deriv
          (fun w : ℝ ↦ intervalFullSemigroupOperator (t - s) (F s) w) y) x =
        ∫ s in (0 : ℝ)..t, deriv (fun y : ℝ ↦ deriv
          (fun w : ℝ ↦ intervalFullSemigroupOperator (t - s) (F s) w) y) x :=
    intervalIntegral.integral_add_adjacent_intervals hOldInt_t hTailInt_t
  let Oz : ℝ := ∫ s in (0 : ℝ)..a, deriv (fun y : ℝ ↦ deriv
    (fun w : ℝ ↦ intervalFullSemigroupOperator (z.1 - s) (F s) w) y) z.2
  let Ot : ℝ := ∫ s in (0 : ℝ)..a, deriv (fun y : ℝ ↦ deriv
    (fun w : ℝ ↦ intervalFullSemigroupOperator (t - s) (F s) w) y) x
  let Tz : ℝ := ∫ s in a..z.1, deriv (fun y : ℝ ↦ deriv
    (fun w : ℝ ↦ intervalFullSemigroupOperator (z.1 - s) (F s) w) y) z.2
  let Tt : ℝ := ∫ s in a..t, deriv (fun y : ℝ ↦ deriv
    (fun w : ℝ ↦ intervalFullSemigroupOperator (t - s) (F s) w) y) x
  have hOld_small' : |Oz - Ot| < eps / 3 := by
    simpa [Oz, Ot, Real.dist_eq] using hOld_small
  have hTz_small : |Tz| < eps / 3 := by
    simpa [Tz] using hTail_z_small
  have hTt_small : |Tt| < eps / 3 := by
    simpa [Tt] using hTail_t_small
  have hSplit_z' : Oz + Tz =
      ∫ s in (0 : ℝ)..z.1, deriv (fun y : ℝ ↦ deriv
        (fun w : ℝ ↦ intervalFullSemigroupOperator (z.1 - s) (F s) w) y) z.2 := by
    simpa [Oz, Tz] using hSplit_z
  have hSplit_t' : Ot + Tt =
      ∫ s in (0 : ℝ)..t, deriv (fun y : ℝ ↦ deriv
        (fun w : ℝ ↦ intervalFullSemigroupOperator (t - s) (F s) w) y) x := by
    simpa [Ot, Tt] using hSplit_t
  rw [Real.dist_eq, ← hSplit_z', ← hSplit_t']
  change |(Oz + Tz) - (Ot + Tt)| < eps
  have htri : |(Oz + Tz) - (Ot + Tt)| ≤
      |Oz - Ot| + |Tz| + |Tt| := by
    calc
      |(Oz + Tz) - (Ot + Tt)| = |(Oz - Ot) + (Tz - Tt)| := by ring_nf
      _ ≤ |Oz - Ot| + |Tz - Tt| := abs_add_le _ _
      _ ≤ |Oz - Ot| + (|Tz| + |Tt|) := by
        gcongr
        exact abs_sub Tz Tt
      _ = |Oz - Ot| + |Tz| + |Tt| := by ring
  linarith
