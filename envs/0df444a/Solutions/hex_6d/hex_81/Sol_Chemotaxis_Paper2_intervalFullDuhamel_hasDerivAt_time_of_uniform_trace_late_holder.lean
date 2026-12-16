-- Prove2me | solution 1 for Chemotaxis.Paper2.intervalFullDuhamel_hasDerivAt_time_of_uniform_trace_late_holder
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:30:40.950385+00:00
-- url     : https://prove2.me/submissions/a84bbb48-2251-4c7c-84e1-867f520c190d

import Definitions.hex_1c.hex_d3.Def_Chemotaxis_PDE_Interval_FullKernelCosineExpansion
import Definitions.hex_a8.hex_9c.Def_Chemotaxis_Paper2_IntervalDuhamelIntegrability
import Definitions.hex_d1.hex_e2.Def_Chemotaxis_Paper2_IntervalFullDuhamelSpatialC2
import Definitions.hex_f8.hex_cd.Def_Chemotaxis_Paper2_IntervalMildPicardRegularity
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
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
import Mathlib.Analysis.Normed.Group.Tannery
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
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Theorems.hex_38.hex_75.Thm_Chemotaxis_Paper2_fixedOldHistory_hasDerivAt
import Theorems.hex_81.hex_a8.Thm_Chemotaxis_Paper2_leftDeletedTailAverage_tendsto_trace
import Theorems.hex_09.hex_7b.Thm_Chemotaxis_Paper2_rightTailAverage_tendsto_trace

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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The propagator's second `x`-derivative `∂ₓₓS(σ)h`, written as the spectral second
value `unitIntervalCosineHeatSecondValue σ ĥ` — a globally `C²` cosine series, hence
CONTINUOUS on all of `ℝ` (incl. the endpoints `0,1`).  On the OPEN interior the two
agree (`intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo`); this spectral
form is the endpoint-robust representative used to close the `Icc` estimate. -/
theorem neumannHeatSecondValue_continuous {σ : ℝ} (hσ : 0 < σ) {h : ℝ → ℝ}
    {M : ℝ} (hM : ∀ n, |cosineCoeffs h n| ≤ M) :
    Continuous (fun x : ℝ => unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) x) :=
  unitIntervalCosineHeatSecondValue_continuous hσ hM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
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
open Chemotaxis.PDE
open Filter Set Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- At positive time, the target-time derivative of the full Neumann semigroup
is its literal second spatial derivative at every point of the closed interval.

This is the public endpoint-safe wrapper around
`unitIntervalCosineHeatValue_hasDerivAt_time` and
`intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc`. -/
theorem intervalFullSemigroupOperator_hasDerivAt_time_secondDeriv_Icc
    {t x : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ n, |cosineCoeffs f n| ≤ M)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun r : ℝ => intervalFullSemigroupOperator r f x)
      (deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator t f z) y) x)
      t := by
  have htime :
      HasDerivAt
        (fun r : ℝ => unitIntervalCosineHeatValue r (cosineCoeffs f) x)
        (unitIntervalCosineHeatSecondValue t (cosineCoeffs f) x) t :=
    Chemotaxis.IntervalDuhamelClosedC2.unitIntervalCosineHeatValue_hasDerivAt_time
      ht hM
  have htime_semigroup :
      HasDerivAt
        (fun r : ℝ => intervalFullSemigroupOperator r f x)
        (unitIntervalCosineHeatSecondValue t (cosineCoeffs f) x) t := by
    refine htime.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact
      Chemotaxis.FullKernelCosineExpansion.intervalFullSemigroupOperator_eq_cosineHeatValue_Icc
        hr hf hM hx
  rw [intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc ht hf hM hx]
  exact htime_semigroup
end Chemotaxis.Paper2
end
end

section
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator weightedHeatHessConst)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem source_cosineCoeff_bound
    {CQ : ℝ} (hCQ : 0 ≤ CQ) {H : ℝ → ℝ → ℝ}
    (hH_cont : ∀ s, Continuous (H s))
    (hH_bound : ∀ s y, |H s y| ≤ CQ) :
    ∀ s n, |Chemotaxis.IntervalNeumannFullKernel.cosineCoeffs (H s) n| ≤ 2 * CQ := by
  intro s n
  exact cosineCoeffs_abs_le_of_continuous_bounded
    (hH_cont s).continuousOn hCQ (fun y _hy => hH_bound s y) n
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem fullDuhamelValueIntegrand_hasDerivAt_time
    {CQ : ℝ} (hCQ : 0 ≤ CQ) {H : ℝ → ℝ → ℝ}
    (hH_cont : ∀ s, Continuous (H s))
    (hH_bound : ∀ s y, |H s y| ≤ CQ)
    {r s x : ℝ} (hsr : s < r) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun q : ℝ => fullDuhamelValueIntegrand H q s x)
      (fullDuhamelHessIntegrand H r s x) r := by
  have hbase := intervalFullSemigroupOperator_hasDerivAt_time_secondDeriv_Icc
    (t := r - s) (x := x) (sub_pos.mpr hsr) (hH_cont s)
    (source_cosineCoeff_bound hCQ hH_cont hH_bound s) hx
  have hshift : HasDerivAt (fun q : ℝ => q - s) 1 r :=
    (hasDerivAt_id r).sub_const s
  have hsimpa := hbase.comp r hshift
  simp only [mul_one, fullDuhamelValueIntegrand, fullDuhamelHessIntegrand] at hsimpa ⊢; exact hsimpa
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem integral_sub_rpow_hessian_from_from_26fc27039d
    {a t theta : ℝ} (hat : a ≤ t) (htheta0 : 0 < theta) :
    (∫ s in a..t, (t - s) ^ (-1 + theta / 2 : ℝ)) =
      (t - a) ^ (theta / 2 : ℝ) / (theta / 2) := by
  have hshift := intervalIntegral.integral_comp_add_right
    (f := fun s : ℝ => (t - s) ^ (-1 + theta / 2 : ℝ))
    (a := (0 : ℝ)) (b := t - a) a
  have heq : (fun r : ℝ => (t - (r + a)) ^ (-1 + theta / 2 : ℝ)) =
      fun r : ℝ => ((t - a) - r) ^ (-1 + theta / 2 : ℝ) := by
    funext r
    congr 1
    ring
  have hbase :=
    Chemotaxis.IntervalNeumannFullKernel.integral_sub_rpow_hessian
      (t := t - a) (sub_nonneg.mpr hat) htheta0
  rw [heq] at hshift
  simpa using hshift.symm.trans hbase
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem lateHessIntegral_abs_bound
    {a t theta CQ HQ : ℝ} (hat : a < t) (hta : t / 2 < a)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hHQ : 0 ≤ HQ) {H : ℝ → ℝ → ℝ}
    (hH_int : ∀ s, Integrable (H s) (intervalMeasure 1))
    (hH_bound : ∀ s y, |H s y| ≤ CQ)
    (hH_holder : ∀ s, t / 2 < s → s < t →
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ q ∈ Set.Ioo (0 : ℝ) 1,
        |H s p - H s q| ≤ HQ * |p - q| ^ theta)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |∫ s in a..t, fullDuhamelHessIntegrand H t s x| ≤
      (weightedHeatHessConst theta * HQ) *
        ((t - a) ^ (theta / 2 : ℝ) / (theta / 2)) := by
  let Ctheta : ℝ := weightedHeatHessConst theta * HQ
  let g : ℝ → ℝ := fun s => Ctheta * (t - s) ^ (-1 + theta / 2 : ℝ)
  have ht0 : 0 < t := by linarith [hat, hta]
  have ha0 : 0 ≤ a := by linarith [hta, ht0]
  have hg_int : IntervalIntegrable g volume a t := by
    have hbase :=
      (Chemotaxis.IntervalNeumannFullKernel.intervalIntegrable_sub_rpow_hessian
        (t := t) htheta0).const_mul Ctheta
    exact hbase.mono_set (by
      rw [Set.uIcc_of_le hat.le, Set.uIcc_of_le ht0.le]
      exact Set.Icc_subset_Icc ha0 le_rfl)
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact Real.volume_singleton
  have hpt : ∀ᵐ s : ℝ ∂volume, s ∈ Set.Ioc a t →
      ‖fullDuhamelHessIntegrand H t s x‖ ≤ g s := by
    filter_upwards [hne] with s hst_ne hs
    have hst : s < t := lt_of_le_of_ne hs.2 hst_ne
    have hts2 : t / 2 < s := hta.trans hs.1
    have hlag : 0 < t - s := sub_pos.mpr hst
    rw [Real.norm_eq_abs]
    dsimp [fullDuhamelHessIntegrand, g, Ctheta]
    have hraw := intervalFullSemigroupOperator_secondDeriv_abs_le_of_interior_holder_Icc
      hlag htheta0 htheta1 (hH_int s) (hH_bound s) hHQ
        (hH_holder s hts2 hst) hx
    convert hraw using 1; ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le hat.le hpt hg_int
  rw [Real.norm_eq_abs] at hnorm
  calc
    |∫ s in a..t, fullDuhamelHessIntegrand H t s x|
        ≤ ∫ s in a..t, g s := hnorm
    _ = Ctheta * ((t - a) ^ (theta / 2 : ℝ) / (theta / 2)) := by
      rw [show (fun s : ℝ => g s) =
          fun s : ℝ => Ctheta * (t - s) ^ (-1 + theta / 2 : ℝ) by rfl,
        intervalIntegral.integral_const_mul,
        _root_.Chemotaxis.Paper2.integral_sub_rpow_hessian_from_from_26fc27039d hat.le htheta0]
    _ = (weightedHeatHessConst theta * HQ) *
          ((t - a) ^ (theta / 2 : ℝ) / (theta / 2)) := by rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem rightLateHistorySlope_abs_bound
    {a t r theta CQ HQ : ℝ} (hat : a < t) (htr : t < r) (hta : t / 2 < a)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hCQ : 0 ≤ CQ) (hHQ : 0 ≤ HQ) {H : ℝ → ℝ → ℝ}
    (hH_cont : ∀ s, Continuous (H s))
    (hH_int : ∀ s, Integrable (H s) (intervalMeasure 1))
    (hH_bound : ∀ s y, |H s y| ≤ CQ)
    (hH_holder : ∀ s, t / 2 < s → s < t →
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ q ∈ Set.Ioo (0 : ℝ) 1,
        |H s p - H s q| ≤ HQ * |p - q| ^ theta)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |∫ s in a..t, slope
        (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r| ≤
      (weightedHeatHessConst theta * HQ) *
        ((t - a) ^ (theta / 2 : ℝ) / (theta / 2)) := by
  let Ctheta : ℝ := weightedHeatHessConst theta * HQ
  let g : ℝ → ℝ := fun s => Ctheta * (t - s) ^ (-1 + theta / 2 : ℝ)
  have ht0 : 0 < t := by linarith [hat, hta]
  have ha0 : 0 ≤ a := by linarith [hta, ht0]
  have hg_int : IntervalIntegrable g volume a t := by
    have hbase :=
      (Chemotaxis.IntervalNeumannFullKernel.intervalIntegrable_sub_rpow_hessian
        (t := t) htheta0).const_mul Ctheta
    exact hbase.mono_set (by
      rw [Set.uIcc_of_le hat.le, Set.uIcc_of_le ht0.le]
      exact Set.Icc_subset_Icc ha0 le_rfl)
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact Real.volume_singleton
  have hpt : ∀ᵐ s : ℝ ∂volume, s ∈ Set.Ioc a t →
      ‖slope (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r‖ ≤ g s := by
    filter_upwards [hne] with s hst_ne hs
    have hst : s < t := lt_of_le_of_ne hs.2 hst_ne
    have hts2 : t / 2 < s := hta.trans hs.1
    have hdiff : ∀ q ∈ Set.Icc t r,
        DifferentiableAt ℝ (fun w : ℝ => fullDuhamelValueIntegrand H w s x) q := by
      intro q hq
      exact (fullDuhamelValueIntegrand_hasDerivAt_time hCQ hH_cont hH_bound
        (hst.trans_le hq.1) hx).differentiableAt
    have hderiv : ∀ q ∈ Set.Icc t r,
        ‖deriv (fun w : ℝ => fullDuhamelValueIntegrand H w s x) q‖ ≤ g s := by
      intro q hq
      have hlag : 0 < q - s := sub_pos.mpr (hst.trans_le hq.1)
      have hbase : t - s ≤ q - s := by linarith [hq.1]
      have hp_nonpos : (-1 + theta / 2 : ℝ) ≤ 0 := by linarith
      have hp := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hst) hbase hp_nonpos
      have hraw := intervalFullSemigroupOperator_secondDeriv_abs_le_of_interior_holder_Icc
        hlag htheta0 htheta1 (hH_int s) (hH_bound s) hHQ
          (hH_holder s hts2 hst) hx
      rw [(fullDuhamelValueIntegrand_hasDerivAt_time hCQ hH_cont hH_bound
        (sub_pos.mp hlag) hx).deriv, Real.norm_eq_abs]
      exact hraw.trans (by
        dsimp [g, Ctheta]
        have hCnn : 0 ≤ weightedHeatHessConst theta * HQ :=
          mul_nonneg
            (Chemotaxis.IntervalNeumannFullKernel.weightedHeatHessConst_nonneg theta) hHQ
        nlinarith)
    have hmv := (convex_Icc t r).norm_image_sub_le_of_norm_deriv_le
      hdiff hderiv (left_mem_Icc.mpr htr.le) (right_mem_Icc.mpr htr.le)
    have hden : 0 < ‖r - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr htr.ne')
    rw [slope_def_field, norm_div]
    exact (div_le_iff₀ hden).2 hmv
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le hat.le hpt hg_int
  rw [Real.norm_eq_abs] at hnorm
  calc
    |∫ s in a..t, slope
        (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r|
        ≤ ∫ s in a..t, g s := hnorm
    _ = Ctheta * ((t - a) ^ (theta / 2 : ℝ) / (theta / 2)) := by
      rw [show (fun s : ℝ => g s) =
          fun s : ℝ => Ctheta * (t - s) ^ (-1 + theta / 2 : ℝ) by rfl,
        intervalIntegral.integral_const_mul,
        _root_.Chemotaxis.Paper2.integral_sub_rpow_hessian_from_from_26fc27039d hat.le htheta0]
    _ = (weightedHeatHessConst theta * HQ) *
          ((t - a) ^ (theta / 2 : ℝ) / (theta / 2)) := by rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem leftLateHistorySlope_abs_bound
    {a r t theta CQ HQ : ℝ} (har : a < r) (hrt : r < t) (hta : t / 2 < a)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hCQ : 0 ≤ CQ) (hHQ : 0 ≤ HQ) {H : ℝ → ℝ → ℝ}
    (hH_cont : ∀ s, Continuous (H s))
    (hH_int : ∀ s, Integrable (H s) (intervalMeasure 1))
    (hH_bound : ∀ s y, |H s y| ≤ CQ)
    (hH_holder : ∀ s, t / 2 < s → s < t →
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ q ∈ Set.Ioo (0 : ℝ) 1,
        |H s p - H s q| ≤ HQ * |p - q| ^ theta)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |∫ s in a..r, slope
        (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r| ≤
      (weightedHeatHessConst theta * HQ) *
        ((t - a) ^ (theta / 2 : ℝ) / (theta / 2)) := by
  let Ctheta : ℝ := weightedHeatHessConst theta * HQ
  let gr : ℝ → ℝ := fun s => Ctheta * (r - s) ^ (-1 + theta / 2 : ℝ)
  have ht0 : 0 < t := by linarith [har, hrt, hta]
  have ha0 : 0 ≤ a := by linarith [hta, ht0]
  have hr0 : 0 < r := lt_of_le_of_lt ha0 har
  have hgr_int : IntervalIntegrable gr volume a r := by
    have hbase :=
      (Chemotaxis.IntervalNeumannFullKernel.intervalIntegrable_sub_rpow_hessian
        (t := r) htheta0).const_mul Ctheta
    exact hbase.mono_set (by
      rw [Set.uIcc_of_le har.le, Set.uIcc_of_le hr0.le]
      exact Set.Icc_subset_Icc ha0 le_rfl)
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ r := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact Real.volume_singleton
  have hpt : ∀ᵐ s : ℝ ∂volume, s ∈ Set.Ioc a r →
      ‖slope (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r‖ ≤ gr s := by
    filter_upwards [hne] with s hsr_ne hs
    have hsr : s < r := lt_of_le_of_ne hs.2 hsr_ne
    have hst : s < t := hsr.trans hrt
    have hts2 : t / 2 < s := hta.trans hs.1
    have hdiff : ∀ q ∈ Set.Icc r t,
        DifferentiableAt ℝ (fun w : ℝ => fullDuhamelValueIntegrand H w s x) q := by
      intro q hq
      exact (fullDuhamelValueIntegrand_hasDerivAt_time hCQ hH_cont hH_bound
        (hsr.trans_le hq.1) hx).differentiableAt
    have hderiv : ∀ q ∈ Set.Icc r t,
        ‖deriv (fun w : ℝ => fullDuhamelValueIntegrand H w s x) q‖ ≤ gr s := by
      intro q hq
      have hlag : 0 < q - s := sub_pos.mpr (hsr.trans_le hq.1)
      have hbase : r - s ≤ q - s := by linarith [hq.1]
      have hp_nonpos : (-1 + theta / 2 : ℝ) ≤ 0 := by linarith
      have hp := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hsr) hbase hp_nonpos
      have hraw := intervalFullSemigroupOperator_secondDeriv_abs_le_of_interior_holder_Icc
        hlag htheta0 htheta1 (hH_int s) (hH_bound s) hHQ
          (hH_holder s hts2 hst) hx
      rw [(fullDuhamelValueIntegrand_hasDerivAt_time hCQ hH_cont hH_bound
        (sub_pos.mp hlag) hx).deriv, Real.norm_eq_abs]
      exact hraw.trans (by
        dsimp [gr, Ctheta]
        have hCnn : 0 ≤ weightedHeatHessConst theta * HQ :=
          mul_nonneg
            (Chemotaxis.IntervalNeumannFullKernel.weightedHeatHessConst_nonneg theta) hHQ
        nlinarith)
    have hmv := (convex_Icc r t).norm_image_sub_le_of_norm_deriv_le
      hdiff hderiv (right_mem_Icc.mpr hrt.le) (left_mem_Icc.mpr hrt.le)
    have hden : 0 < ‖r - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hrt.ne)
    rw [slope_def_field, norm_div]
    exact (div_le_iff₀ hden).2 hmv
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le har.le hpt hgr_int
  rw [Real.norm_eq_abs] at hnorm
  have hCnn : 0 ≤ Ctheta := by
    dsimp [Ctheta]
    exact mul_nonneg
      (Chemotaxis.IntervalNeumannFullKernel.weightedHeatHessConst_nonneg theta) hHQ
  have hhalf : 0 < theta / 2 := by linarith
  have hpow : (r - a) ^ (theta / 2 : ℝ) ≤ (t - a) ^ (theta / 2 : ℝ) :=
    Real.rpow_le_rpow (sub_nonneg.mpr har.le) (by linarith) hhalf.le
  calc
    |∫ s in a..r, slope
        (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r|
        ≤ ∫ s in a..r, gr s := hnorm
    _ = Ctheta * ((r - a) ^ (theta / 2 : ℝ) / (theta / 2)) := by
      rw [show (fun s : ℝ => gr s) =
          fun s : ℝ => Ctheta * (r - s) ^ (-1 + theta / 2 : ℝ) by rfl,
        intervalIntegral.integral_const_mul,
        _root_.Chemotaxis.Paper2.integral_sub_rpow_hessian_from_from_26fc27039d har.le htheta0]
    _ ≤ Ctheta * ((t - a) ^ (theta / 2 : ℝ) / (theta / 2)) := by
      gcongr
    _ = (weightedHeatHessConst theta * HQ) *
          ((t - a) ^ (theta / 2 : ℝ) / (theta / 2)) := by rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_secondDeriv_Linfty_pointwise_inv_t) in
 theorem fixedHess_intervalIntegrable
    {a t CQ : ℝ} (ha0 : 0 ≤ a) (hat : a < t) (hCQ : 0 ≤ CQ)
    {H : ℝ → ℝ → ℝ}
    (hH_meas : Measurable (Function.uncurry H))
    (hH_int : ∀ s, Integrable (H s) (intervalMeasure 1))
    (hH_bound : ∀ s y, |H s y| ≤ CQ)
    {x : ℝ} :
    IntervalIntegrable (fun s : ℝ => fullDuhamelHessIntegrand H t s x)
      volume 0 a := by
  have ht0 : 0 < t := lt_of_le_of_lt ha0 hat
  have hH_ae : AEStronglyMeasurable (Function.uncurry H)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod (intervalMeasure 1)) :=
    hH_meas.aestronglyMeasurable
  have hmeas_full :=
    intervalFullSemigroupOperator_s_dependent_secondDeriv_aestronglyMeasurable_xZero
      ht0 hH_ae hH_int hH_bound x
  have hsub : Set.uIoc (0 : ℝ) a ⊆ Set.uIoc (0 : ℝ) t := by
    rw [Set.uIoc_of_le ha0, Set.uIoc_of_le ht0.le]
    exact Set.Ioc_subset_Ioc le_rfl hat.le
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ => fullDuhamelHessIntegrand H t s x)
      (volume.restrict (Set.uIoc (0 : ℝ) a)) := by
    have hm := hmeas_full.mono_measure (Measure.restrict_mono hsub le_rfl)
    simpa [fullDuhamelHessIntegrand] using hm
  let Cmix : ℝ := 5 * Real.sqrt 2 / 2
  let B : ℝ := Cmix * (t - a) ^ (-(1 : ℝ)) * CQ
  refine IntervalIntegrable.mono_fun'
    (f := fun s : ℝ => fullDuhamelHessIntegrand H t s x)
    (g := fun _ : ℝ => B) intervalIntegrable_const hmeas ?_
  refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact Real.volume_singleton
  filter_upwards [hne] with s hst_ne hs
  rw [Set.uIoc_of_le ha0] at hs
  have hst : s < t := hs.2.trans_lt hat
  have hlag : 0 < t - s := sub_pos.mpr hst
  have hbase : t - a ≤ t - s := by linarith [hs.2]
  have hp : (t - s) ^ (-(1 : ℝ)) ≤ (t - a) ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hat) hbase (by norm_num)
  have hraw :=
    intervalFullSemigroupOperator_secondDeriv_Linfty_pointwise_inv_t
      hlag (hH_int s).aestronglyMeasurable (hH_bound s) x
  rw [Real.norm_eq_abs]
  dsimp [fullDuhamelHessIntegrand, B, Cmix]
  exact hraw.trans (by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (by positivity)) hCQ)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem lateHess_intervalIntegrable
    {a t theta CQ HQ : ℝ} (hat : a < t) (hta : t / 2 < a)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hHQ : 0 ≤ HQ) {H : ℝ → ℝ → ℝ}
    (hH_meas : Measurable (Function.uncurry H))
    (hH_int : ∀ s, Integrable (H s) (intervalMeasure 1))
    (hH_bound : ∀ s y, |H s y| ≤ CQ)
    (hH_holder : ∀ s, t / 2 < s → s < t →
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ q ∈ Set.Ioo (0 : ℝ) 1,
        |H s p - H s q| ≤ HQ * |p - q| ^ theta)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s : ℝ => fullDuhamelHessIntegrand H t s x)
      volume a t := by
  have ht0 : 0 < t := by linarith [hat, hta]
  have ha0 : 0 ≤ a := by linarith [hta, ht0]
  have hH_ae : AEStronglyMeasurable (Function.uncurry H)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod (intervalMeasure 1)) :=
    hH_meas.aestronglyMeasurable
  have hmeas_full :=
    intervalFullSemigroupOperator_s_dependent_secondDeriv_aestronglyMeasurable_xZero
      ht0 hH_ae hH_int hH_bound x
  have hsub : Set.uIoc a t ⊆ Set.uIoc (0 : ℝ) t := by
    rw [Set.uIoc_of_le hat.le, Set.uIoc_of_le ht0.le]
    exact Set.Ioc_subset_Ioc ha0 le_rfl
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ => fullDuhamelHessIntegrand H t s x)
      (volume.restrict (Set.uIoc a t)) := by
    have hm := hmeas_full.mono_measure (Measure.restrict_mono hsub le_rfl)
    simpa [fullDuhamelHessIntegrand] using hm
  let Ctheta : ℝ := weightedHeatHessConst theta * HQ
  let g : ℝ → ℝ := fun s => Ctheta * (t - s) ^ (-1 + theta / 2 : ℝ)
  have hg_int : IntervalIntegrable g volume a t := by
    have hbase :=
      (Chemotaxis.IntervalNeumannFullKernel.intervalIntegrable_sub_rpow_hessian
        (t := t) htheta0).const_mul Ctheta
    exact hbase.mono_set (by
      rw [Set.uIcc_of_le hat.le, Set.uIcc_of_le ht0.le]
      exact Set.Icc_subset_Icc ha0 le_rfl)
  refine IntervalIntegrable.mono_fun'
    (f := fun s : ℝ => fullDuhamelHessIntegrand H t s x)
    (g := g) hg_int hmeas ?_
  refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact Real.volume_singleton
  filter_upwards [hne] with s hst_ne hs
  rw [Set.uIoc_of_le hat.le] at hs
  have hst : s < t := lt_of_le_of_ne hs.2 hst_ne
  have hts2 : t / 2 < s := hta.trans hs.1
  have hlag : 0 < t - s := sub_pos.mpr hst
  rw [Real.norm_eq_abs]
  dsimp [fullDuhamelHessIntegrand, g, Ctheta]
  have hraw := intervalFullSemigroupOperator_secondDeriv_abs_le_of_interior_holder_Icc
    hlag htheta0 htheta1 (hH_int s) (hH_bound s) hHQ
      (hH_holder s hts2 hst) hx
  convert hraw using 1; ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem rightFullDuhamelSlope_decomp
    {a t r CQ : ℝ} (ha0 : 0 ≤ a) (hat : a < t) (htr : t < r)
    (hCQ : 0 ≤ CQ) {H : ℝ → ℝ → ℝ}
    (hH_meas : Measurable (Function.uncurry H))
    (hH_bound : ∀ s y, |H s y| ≤ CQ) {x : ℝ} :
    slope (fun q : ℝ =>
        ∫ s in (0 : ℝ)..q, fullDuhamelValueIntegrand H q s x) t r =
      slope (fun q : ℝ =>
        ∫ s in (0 : ℝ)..a, fullDuhamelValueIntegrand H q s x) t r +
      (∫ s in a..t, slope
        (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r) +
      (∫ s in t..r, fullDuhamelValueIntegrand H r s x) / (r - t) := by
  have ht0 : 0 < t := lt_of_le_of_lt ha0 hat
  have hr0 : 0 < r := ht0.trans htr
  have hVr :=
    Chemotaxis.IntervalDuhamelIntegrability.valueDuhamel_intervalIntegrable_of_joint_measurable
      hr0 hH_meas hCQ hH_bound x
  have hVt :=
    Chemotaxis.IntervalDuhamelIntegrability.valueDuhamel_intervalIntegrable_of_joint_measurable
      ht0 hH_meas hCQ hH_bound x
  have hVr0a := hVr.mono_set (by
    rw [Set.uIcc_of_le ha0, Set.uIcc_of_le hr0.le]
    exact Set.Icc_subset_Icc le_rfl (hat.le.trans htr.le))
  have hVra_t := hVr.mono_set (by
    rw [Set.uIcc_of_le hat.le, Set.uIcc_of_le hr0.le]
    exact Set.Icc_subset_Icc ha0 htr.le)
  have hVrt_r := hVr.mono_set (by
    rw [Set.uIcc_of_le htr.le, Set.uIcc_of_le hr0.le]
    exact Set.Icc_subset_Icc ht0.le le_rfl)
  have hVra_r := hVr.mono_set (by
    rw [Set.uIcc_of_le (hat.trans htr).le, Set.uIcc_of_le hr0.le]
    exact Set.Icc_subset_Icc ha0 le_rfl)
  have hVt0a := hVt.mono_set (by
    rw [Set.uIcc_of_le ha0, Set.uIcc_of_le ht0.le]
    exact Set.Icc_subset_Icc le_rfl hat.le)
  have hVta_t := hVt.mono_set (by
    rw [Set.uIcc_of_le hat.le, Set.uIcc_of_le ht0.le]
    exact Set.Icc_subset_Icc ha0 le_rfl)
  have hUr : (∫ s in (0 : ℝ)..r, fullDuhamelValueIntegrand H r s x) =
      (∫ s in (0 : ℝ)..a, fullDuhamelValueIntegrand H r s x) +
        ∫ s in a..r, fullDuhamelValueIntegrand H r s x :=
    (intervalIntegral.integral_add_adjacent_intervals hVr0a hVra_r).symm
  have hUt : (∫ s in (0 : ℝ)..t, fullDuhamelValueIntegrand H t s x) =
      (∫ s in (0 : ℝ)..a, fullDuhamelValueIntegrand H t s x) +
        ∫ s in a..t, fullDuhamelValueIntegrand H t s x :=
    (intervalIntegral.integral_add_adjacent_intervals hVt0a hVta_t).symm
  have hBr : (∫ s in a..r, fullDuhamelValueIntegrand H r s x) =
      (∫ s in a..t, fullDuhamelValueIntegrand H r s x) +
        ∫ s in t..r, fullDuhamelValueIntegrand H r s x :=
    (intervalIntegral.integral_add_adjacent_intervals hVra_t hVrt_r).symm
  have hsl : (∫ s in a..t, slope
      (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r) =
      ((∫ s in a..t, fullDuhamelValueIntegrand H r s x) -
        ∫ s in a..t, fullDuhamelValueIntegrand H t s x) / (r - t) := by
    rw [show (fun s : ℝ => slope
          (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r) =
        fun s : ℝ => (fullDuhamelValueIntegrand H r s x -
          fullDuhamelValueIntegrand H t s x) / (r - t) by
      funext s
      rw [slope_def_field]]
    simp only [fullDuhamelValueIntegrand]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub hVra_t hVta_t]
  rw [slope_def_field, slope_def_field, hUr, hUt, hBr, hsl]
  field_simp [sub_ne_zero.mpr htr.ne']
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem leftFullDuhamelSlope_decomp
    {a r t CQ : ℝ} (ha0 : 0 ≤ a) (har : a < r) (hrt : r < t)
    (hCQ : 0 ≤ CQ) {H : ℝ → ℝ → ℝ}
    (hH_meas : Measurable (Function.uncurry H))
    (hH_bound : ∀ s y, |H s y| ≤ CQ) {x : ℝ} :
    slope (fun q : ℝ =>
        ∫ s in (0 : ℝ)..q, fullDuhamelValueIntegrand H q s x) t r =
      slope (fun q : ℝ =>
        ∫ s in (0 : ℝ)..a, fullDuhamelValueIntegrand H q s x) t r +
      (∫ s in a..r, slope
        (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r) +
      (∫ s in r..t, fullDuhamelValueIntegrand H t s x) / (t - r) := by
  have hr0 : 0 < r := lt_of_le_of_lt ha0 har
  have ht0 : 0 < t := hr0.trans hrt
  have hVr :=
    Chemotaxis.IntervalDuhamelIntegrability.valueDuhamel_intervalIntegrable_of_joint_measurable
      hr0 hH_meas hCQ hH_bound x
  have hVt :=
    Chemotaxis.IntervalDuhamelIntegrability.valueDuhamel_intervalIntegrable_of_joint_measurable
      ht0 hH_meas hCQ hH_bound x
  have hVr0a := hVr.mono_set (by
    rw [Set.uIcc_of_le ha0, Set.uIcc_of_le hr0.le]
    exact Set.Icc_subset_Icc le_rfl har.le)
  have hVra_r := hVr.mono_set (by
    rw [Set.uIcc_of_le har.le, Set.uIcc_of_le hr0.le]
    exact Set.Icc_subset_Icc ha0 le_rfl)
  have hVt0a := hVt.mono_set (by
    rw [Set.uIcc_of_le ha0, Set.uIcc_of_le ht0.le]
    exact Set.Icc_subset_Icc le_rfl (har.le.trans hrt.le))
  have hVta_r := hVt.mono_set (by
    rw [Set.uIcc_of_le har.le, Set.uIcc_of_le ht0.le]
    exact Set.Icc_subset_Icc ha0 hrt.le)
  have hVtr_t := hVt.mono_set (by
    rw [Set.uIcc_of_le hrt.le, Set.uIcc_of_le ht0.le]
    exact Set.Icc_subset_Icc hr0.le le_rfl)
  have hVta_t := hVt.mono_set (by
    rw [Set.uIcc_of_le (har.trans hrt).le, Set.uIcc_of_le ht0.le]
    exact Set.Icc_subset_Icc ha0 le_rfl)
  have hUr : (∫ s in (0 : ℝ)..r, fullDuhamelValueIntegrand H r s x) =
      (∫ s in (0 : ℝ)..a, fullDuhamelValueIntegrand H r s x) +
        ∫ s in a..r, fullDuhamelValueIntegrand H r s x :=
    (intervalIntegral.integral_add_adjacent_intervals hVr0a hVra_r).symm
  have hUt : (∫ s in (0 : ℝ)..t, fullDuhamelValueIntegrand H t s x) =
      (∫ s in (0 : ℝ)..a, fullDuhamelValueIntegrand H t s x) +
        ∫ s in a..t, fullDuhamelValueIntegrand H t s x :=
    (intervalIntegral.integral_add_adjacent_intervals hVt0a hVta_t).symm
  have hBt : (∫ s in a..t, fullDuhamelValueIntegrand H t s x) =
      (∫ s in a..r, fullDuhamelValueIntegrand H t s x) +
        ∫ s in r..t, fullDuhamelValueIntegrand H t s x :=
    (intervalIntegral.integral_add_adjacent_intervals hVta_r hVtr_t).symm
  have hsl : (∫ s in a..r, slope
      (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r) =
      ((∫ s in a..r, fullDuhamelValueIntegrand H r s x) -
        ∫ s in a..r, fullDuhamelValueIntegrand H t s x) / (r - t) := by
    rw [show (fun s : ℝ => slope
          (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r) =
        fun s : ℝ => (fullDuhamelValueIntegrand H r s x -
          fullDuhamelValueIntegrand H t s x) / (r - t) by
      funext s
      rw [slope_def_field]]
    simp only [fullDuhamelValueIntegrand]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub hVra_r hVta_r]
  rw [slope_def_field, slope_def_field, hUr, hUt, hBt, hsl]
  field_simp [sub_ne_zero.mpr hrt.ne, ne_of_gt (sub_pos.mpr hrt)]
  ring
end Chemotaxis.Paper2
end
end

open MeasureTheory Filter Set Topology
open scoped Topology
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator weightedHeatHessConst)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {t theta CQ HQ : ℝ} (ht : 0 < t)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hCQ : 0 ≤ CQ) (hHQ : 0 ≤ HQ)
    {H : ℝ → ℝ → ℝ}
    (hH_meas : Measurable (Function.uncurry H))
    (hH_cont : ∀ s, Continuous (H s))
    (hH_int : ∀ s, Integrable (H s) (intervalMeasure 1))
    (hH_bound : ∀ s y, |H s y| ≤ CQ)
    (hH_time : TendstoUniformlyOn H (H t) (𝓝 t) (Set.Icc (0 : ℝ) 1))
    (hH_holder : ∀ s, t / 2 < s → s < t →
      ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
        |H s a - H s b| ≤ HQ * |a - b| ^ theta)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun tau : ℝ => ∫ s in (0 : ℝ)..tau,
        intervalFullSemigroupOperator (tau - s) (H s) x)
      ((∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator (t - s) (H s) z) y) x) +
        H t x) t := by
  let p : ℝ := theta / 2
  let Ctheta : ℝ := weightedHeatHessConst theta * HQ
  let E : ℝ → ℝ := fun a => Ctheta * ((t - a) ^ p / p)
  have hp : 0 < p := by dsimp [p]; linarith
  have hCtheta : 0 ≤ Ctheta := by
    dsimp [Ctheta]
    exact mul_nonneg
      (Chemotaxis.IntervalNeumannFullKernel.weightedHeatHessConst_nonneg theta) hHQ
  have hE_nonneg : ∀ a, a ≤ t → 0 ≤ E a := by
    intro a hat'
    dsimp [E]
    exact mul_nonneg hCtheta
      (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hat') _) hp.le)
  have hpow_tend : Tendsto (fun a : ℝ => (t - a) ^ p) (𝓝 t) (𝓝 0) := by
    have hc : ContinuousAt (fun a : ℝ => (t - a) ^ p) t :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hp.le)
    simpa [Real.zero_rpow hp.ne'] using hc.tendsto
  have hE_tend : Tendsto E (𝓝 t) (𝓝 0) := by
    have h := (hpow_tend.div_const p).const_mul Ctheta
    simpa [E] using h
  have hcutoff : ∀ eps > 0, ∃ a : ℝ,
      t / 2 < a ∧ a < t ∧ E a < eps := by
    intro eps heps
    have hleft : Tendsto E (𝓝[<] t) (𝓝 0) :=
      hE_tend.mono_left nhdsWithin_le_nhds
    rw [Metric.tendsto_nhds] at hleft
    have hsmall := hleft eps heps
    have hhalf : Set.Ioo (t / 2) t ∈ 𝓝[<] t :=
      Ioo_mem_nhdsLT (by linarith [ht])
    obtain ⟨a, ha_small, ha⟩ := (hsmall.and hhalf).exists
    refine ⟨a, ha.1, ha.2, ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (hE_nonneg a ha.2.le)] using ha_small
  let U : ℝ → ℝ := fun tau =>
    ∫ s in (0 : ℝ)..tau, fullDuhamelValueIntegrand H tau s x
  let I : ℝ := ∫ s in (0 : ℝ)..t, fullDuhamelHessIntegrand H t s x
  apply hasDerivAt_iff_tendsto_slope_left_right.mpr
  constructor
  · rw [Metric.tendsto_nhds]
    intro eps heps
    obtain ⟨a, hta, hat, hEa⟩ := hcutoff (eps / 4) (by linarith)
    have ha0 : 0 ≤ a := by linarith [hta, ht]
    let I0 : ℝ := ∫ s in (0 : ℝ)..a, fullDuhamelHessIntegrand H t s x
    let Ia : ℝ := ∫ s in a..t, fullDuhamelHessIntegrand H t s x
    have hI0_int := fixedHess_intervalIntegrable ha0 hat hCQ hH_meas hH_int
      hH_bound (x := x)
    have hIa_int := lateHess_intervalIntegrable hat hta htheta0 htheta1 hHQ
      hH_meas hH_int hH_bound hH_holder hx
    have hsplit : I0 + Ia = I := by
      dsimp [I0, Ia, I]
      exact intervalIntegral.integral_add_adjacent_intervals hI0_int hIa_int
    have hfixed := (fixedOldHistory_hasDerivAt ha0 hat hCQ hH_meas hH_cont
      hH_int hH_bound hx).tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)
    rw [Metric.tendsto_nhds] at hfixed
    have hfixed_evt := hfixed (eps / 4) (by linarith)
    have htail := leftDeletedTailAverage_tendsto_trace ht hCQ hH_meas hH_cont
      hH_int hH_bound hH_time hx
    rw [Metric.tendsto_nhds] at htail
    have htail_evt := htail (eps / 4) (by linarith)
    filter_upwards [hfixed_evt, htail_evt, Ioo_mem_nhdsLT hat] with r hfix htailr hr
    have har : a < r := hr.1
    have hrt : r < t := hr.2
    have hdec := leftFullDuhamelSlope_decomp ha0 har hrt hCQ hH_meas
      hH_bound (x := x)
    have hlate := leftLateHistorySlope_abs_bound har hrt hta htheta0 htheta1
      hCQ hHQ hH_cont hH_int hH_bound hH_holder hx
    have hIa := lateHessIntegral_abs_bound hat hta htheta0 htheta1 hHQ
      hH_int hH_bound hH_holder hx
    have hfix_abs :
        |slope (fun q : ℝ => ∫ s in (0 : ℝ)..a,
          fullDuhamelValueIntegrand H q s x) t r - I0| < eps / 4 := by
      simpa [I0, Real.dist_eq] using hfix
    have htail_abs :
        |(∫ s in r..t, fullDuhamelValueIntegrand H t s x) / (t - r) - H t x|
          < eps / 4 := by
      simpa [Real.dist_eq] using htailr
    have hlateE :
        |∫ s in a..r, slope
          (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r| ≤ E a := by
      simpa [E, Ctheta, p] using hlate
    have hIaE : |Ia| ≤ E a := by
      simpa [Ia, E, Ctheta, p] using hIa
    rw [show (fun tau : ℝ => ∫ s in (0 : ℝ)..tau,
      intervalFullSemigroupOperator (tau - s) (H s) x) = U by
        funext tau; rfl]
    rw [show (∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator (t - s) (H s) z) y) x) = I by rfl]
    rw [Real.dist_eq]
    change |slope U t r - (I + H t x)| < eps
    have hdecU : slope U t r =
        slope (fun q : ℝ => ∫ s in (0 : ℝ)..a,
          fullDuhamelValueIntegrand H q s x) t r +
        (∫ s in a..r, slope
          (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r) +
        (∫ s in r..t, fullDuhamelValueIntegrand H t s x) / (t - r) := by
      simpa [U] using hdec
    rw [hdecU, ← hsplit]
    have htri :
        |(slope (fun q : ℝ => ∫ s in (0 : ℝ)..a,
              fullDuhamelValueIntegrand H q s x) t r +
            (∫ s in a..r, slope
              (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r) +
            (∫ s in r..t, fullDuhamelValueIntegrand H t s x) / (t - r)) -
          ((I0 + Ia) + H t x)| ≤
          |slope (fun q : ℝ => ∫ s in (0 : ℝ)..a,
              fullDuhamelValueIntegrand H q s x) t r - I0| +
          |∫ s in a..r, slope
              (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r| +
          |(∫ s in r..t, fullDuhamelValueIntegrand H t s x) / (t - r) - H t x| +
          |Ia| := by
      calc
        _ = |((slope (fun q : ℝ => ∫ s in (0 : ℝ)..a,
                fullDuhamelValueIntegrand H q s x) t r - I0) +
              (∫ s in a..r, slope
                (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r)) +
              ((∫ s in r..t, fullDuhamelValueIntegrand H t s x) / (t - r) -
                H t x) - Ia| := by ring_nf
        _ ≤ |(slope (fun q : ℝ => ∫ s in (0 : ℝ)..a,
                fullDuhamelValueIntegrand H q s x) t r - I0) +
              (∫ s in a..r, slope
                (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r)| +
              |((∫ s in r..t, fullDuhamelValueIntegrand H t s x) / (t - r) -
                H t x) - Ia| := by
          simpa [sub_eq_add_neg, add_assoc] using
            abs_add_le
              ((slope (fun q : ℝ => ∫ s in (0 : ℝ)..a,
                  fullDuhamelValueIntegrand H q s x) t r - I0) +
                (∫ s in a..r, slope
                  (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r))
              (((∫ s in r..t, fullDuhamelValueIntegrand H t s x) / (t - r) -
                H t x) - Ia)
        _ ≤ _ := by
          have h1 := abs_add_le
            (slope (fun q : ℝ => ∫ s in (0 : ℝ)..a,
              fullDuhamelValueIntegrand H q s x) t r - I0)
            (∫ s in a..r, slope
              (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r)
          have h2 := abs_sub
            ((∫ s in r..t, fullDuhamelValueIntegrand H t s x) / (t - r) - H t x) Ia
          linarith
    nlinarith [htri]
  · rw [Metric.tendsto_nhds]
    intro eps heps
    obtain ⟨a, hta, hat, hEa⟩ := hcutoff (eps / 4) (by linarith)
    have ha0 : 0 ≤ a := by linarith [hta, ht]
    let I0 : ℝ := ∫ s in (0 : ℝ)..a, fullDuhamelHessIntegrand H t s x
    let Ia : ℝ := ∫ s in a..t, fullDuhamelHessIntegrand H t s x
    have hI0_int := fixedHess_intervalIntegrable ha0 hat hCQ hH_meas hH_int
      hH_bound (x := x)
    have hIa_int := lateHess_intervalIntegrable hat hta htheta0 htheta1 hHQ
      hH_meas hH_int hH_bound hH_holder hx
    have hsplit : I0 + Ia = I := by
      dsimp [I0, Ia, I]
      exact intervalIntegral.integral_add_adjacent_intervals hI0_int hIa_int
    have hfixed := (fixedOldHistory_hasDerivAt ha0 hat hCQ hH_meas hH_cont
      hH_int hH_bound hx).tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)
    rw [Metric.tendsto_nhds] at hfixed
    have hfixed_evt := hfixed (eps / 4) (by linarith)
    have htail := rightTailAverage_tendsto_trace ht hCQ hH_meas hH_cont
      hH_int hH_bound hH_time hx
    rw [Metric.tendsto_nhds] at htail
    have htail_evt := htail (eps / 4) (by linarith)
    filter_upwards [hfixed_evt, htail_evt, self_mem_nhdsWithin] with r hfix htailr hr
    have htr : t < r := hr
    have hdec := rightFullDuhamelSlope_decomp ha0 hat htr hCQ hH_meas
      hH_bound (x := x)
    have hlate := rightLateHistorySlope_abs_bound hat htr hta htheta0 htheta1
      hCQ hHQ hH_cont hH_int hH_bound hH_holder hx
    have hIa := lateHessIntegral_abs_bound hat hta htheta0 htheta1 hHQ
      hH_int hH_bound hH_holder hx
    have hfix_abs :
        |slope (fun q : ℝ => ∫ s in (0 : ℝ)..a,
          fullDuhamelValueIntegrand H q s x) t r - I0| < eps / 4 := by
      simpa [I0, Real.dist_eq] using hfix
    have htail_abs :
        |(∫ s in t..r, fullDuhamelValueIntegrand H r s x) / (r - t) - H t x|
          < eps / 4 := by
      simpa [Real.dist_eq] using htailr
    have hlateE :
        |∫ s in a..t, slope
          (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r| ≤ E a := by
      simpa [E, Ctheta, p] using hlate
    have hIaE : |Ia| ≤ E a := by
      simpa [Ia, E, Ctheta, p] using hIa
    rw [show (fun tau : ℝ => ∫ s in (0 : ℝ)..tau,
      intervalFullSemigroupOperator (tau - s) (H s) x) = U by
        funext tau; rfl]
    rw [show (∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator (t - s) (H s) z) y) x) = I by rfl]
    rw [Real.dist_eq]
    change |slope U t r - (I + H t x)| < eps
    have hdecU : slope U t r =
        slope (fun q : ℝ => ∫ s in (0 : ℝ)..a,
          fullDuhamelValueIntegrand H q s x) t r +
        (∫ s in a..t, slope
          (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r) +
        (∫ s in t..r, fullDuhamelValueIntegrand H r s x) / (r - t) := by
      simpa [U] using hdec
    rw [hdecU, ← hsplit]
    have htri :
        |(slope (fun q : ℝ => ∫ s in (0 : ℝ)..a,
              fullDuhamelValueIntegrand H q s x) t r +
            (∫ s in a..t, slope
              (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r) +
            (∫ s in t..r, fullDuhamelValueIntegrand H r s x) / (r - t)) -
          ((I0 + Ia) + H t x)| ≤
          |slope (fun q : ℝ => ∫ s in (0 : ℝ)..a,
              fullDuhamelValueIntegrand H q s x) t r - I0| +
          |∫ s in a..t, slope
              (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r| +
          |(∫ s in t..r, fullDuhamelValueIntegrand H r s x) / (r - t) - H t x| +
          |Ia| := by
      calc
        _ = |((slope (fun q : ℝ => ∫ s in (0 : ℝ)..a,
                fullDuhamelValueIntegrand H q s x) t r - I0) +
              (∫ s in a..t, slope
                (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r)) +
              ((∫ s in t..r, fullDuhamelValueIntegrand H r s x) / (r - t) -
                H t x) - Ia| := by ring_nf
        _ ≤ |(slope (fun q : ℝ => ∫ s in (0 : ℝ)..a,
                fullDuhamelValueIntegrand H q s x) t r - I0) +
              (∫ s in a..t, slope
                (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r)| +
              |((∫ s in t..r, fullDuhamelValueIntegrand H r s x) / (r - t) -
                H t x) - Ia| := by
          simpa [sub_eq_add_neg, add_assoc] using
            abs_add_le
              ((slope (fun q : ℝ => ∫ s in (0 : ℝ)..a,
                  fullDuhamelValueIntegrand H q s x) t r - I0) +
                (∫ s in a..t, slope
                  (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r))
              (((∫ s in t..r, fullDuhamelValueIntegrand H r s x) / (r - t) -
                H t x) - Ia)
        _ ≤ _ := by
          have h1 := abs_add_le
            (slope (fun q : ℝ => ∫ s in (0 : ℝ)..a,
              fullDuhamelValueIntegrand H q s x) t r - I0)
            (∫ s in a..t, slope
              (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r)
          have h2 := abs_sub
            ((∫ s in t..r, fullDuhamelValueIntegrand H r s x) / (r - t) - H t x) Ia
          linarith
    nlinarith [htri]
