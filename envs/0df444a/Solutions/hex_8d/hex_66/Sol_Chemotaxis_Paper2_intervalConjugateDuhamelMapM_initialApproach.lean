-- Prove2me | solution 1 for Chemotaxis.Paper2.intervalConjugateDuhamelMapM_initialApproach
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:30:11.525427+00:00
-- url     : https://prove2.me/submissions/35d97961-ee4d-4aff-a2a0-62777c58feec

import Definitions.hex_72.hex_a2.Def_Chemotaxis_Paper2_IntervalDomainMConjugatePicardFloorInhabit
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

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalConjugateBallSupBound
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalGradientDuhamelMap (chemFluxLifted logisticLifted)
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- **Ball-conditional logistic value Duhamel sup bound** (uses the universal
value bound on the `0`-extended cutoff source). -/
theorem valueDuhamel_sup_bound_of_ball
    (p : CM2Params) {T M CL : ℝ} (hM : 0 < M) (hCL : 0 ≤ CL)
    {w : ℝ → intervalDomainPoint → ℝ}
    (hbound : ∀ τ, 0 < τ → τ ≤ T → ∀ x, |w τ x| ≤ M)
    (hLbound : ∀ τ, 0 < τ → τ ≤ T → ∀ y, |logisticLifted p (w τ) y| ≤ CL)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (x : intervalDomainPoint) :
    |∫ s in (0 : ℝ)..t,
        intervalFullSemigroupOperator (t - s) (logisticLifted p (w s)) x.1|
      ≤ T * CL := by
  have _ := hM
  have _ := hbound
  set r : ℝ → ℝ → ℝ :=
    fun s yy => if 0 < s ∧ s ≤ T then logisticLifted p (w s) yy else 0 with hr
  have hr_sup : ∀ s y, |r s y| ≤ CL := by
    intro s yy; simp only [hr]; split_ifs with h
    · exact hLbound s h.1 h.2 yy
    · simpa using hCL
  have hint_eq : (∫ s in (0:ℝ)..t,
        intervalFullSemigroupOperator (t - s) (r s) x.1)
      = ∫ s in (0:ℝ)..t,
        intervalFullSemigroupOperator (t - s) (logisticLifted p (w s)) x.1 := by
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro s hs; rw [Set.uIoc_of_le ht.le] at hs
    simp only [hr, if_pos (And.intro hs.1 (le_trans hs.2 htT))]
  rw [← hint_eq]
  exact Chemotaxis.IntervalDuhamelIntegrability.valueDuhamel_sup_bound_universal
    ht htT hCL hr_sup x.1
end Chemotaxis.IntervalConjugateBallSupBound
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator conjugateDuhamel_sup_bound conjugateDuhamel_diff_sup_bound)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz (powerLip powerLip_nonneg)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Integrability-free version of the faithful general-`m` B-form bound.
This is the interface needed by `PositiveFloorPicardData.hmapsTo`, whose
inputs deliberately do not include joint measurability.  If the time
integrand is not interval-integrable, Mathlib defines its interval integral
to be zero; otherwise the usual kernel estimate applies. -/
theorem conjugateMDuhamel_sup_bound_of_positive_cone_univ
    (p : CM2Params) {T M c CQ : ℝ}
    (hc : 0 < c) (hcM : c ≤ M) (hCQ : 0 ≤ CQ)
    {w : ℝ → intervalDomainPoint → ℝ}
    (hbound : ∀ s, 0 < s → s ≤ T → ∀ x, |w s x| ≤ M)
    (hfloor : ∀ s, 0 < s → s ≤ T → ∀ x, c ≤ w s x)
    (hcont : HasContinuousSlices T w)
    (hQbound : ∀ s, 0 < s → s ≤ T → ∀ y,
      |chemFluxMLifted p (w s) y| ≤ CQ)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (x : intervalDomainPoint) :
    |∫ s in (0 : ℝ)..t,
        intervalConjugateKernelOperator (t - s) (chemFluxMLifted p (w s)) x.1|
      ≤ heatGradientLinftyLinftyConstant * (2 * Real.sqrt T) * CQ := by
  by_cases hint : IntervalIntegrable
      (fun s : ℝ => intervalConjugateKernelOperator (t - s)
        (chemFluxMLifted p (w s)) x.1) volume 0 t
  · exact conjugateDuhamel_sup_bound ht htT
      (fun s hs hsT => chemFluxMLifted_integrable_of_pos_slice p hc hcM
        (hbound s hs hsT) (hfloor s hs hsT) (hcont s hs hsT))
      hCQ hQbound x.1 hint
  · rw [intervalIntegral.integral_undef hint, abs_zero]
    exact mul_nonneg
      (mul_nonneg heatGradientLinftyLinftyConstant_nonneg
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg T))) hCQ
end Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
end
end

open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Filter Topology Set
open scoped BigOperators
open Chemotaxis
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalDomainM)
open Chemotaxis.IntervalMildPicard (HasContinuousSlices)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.IntervalConjugateBallSupBound (valueDuhamel_sup_bound_of_ball)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted intervalConjugateDuhamelMapM chemFluxMLifted_abs_le_of_pos_slice)
open Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds (conjugateMDuhamel_sup_bound_of_positive_cone_univ)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution
    (p : CM2Params) {u₀ : intervalDomainPoint → ℝ}
    (hu₀_cont : Continuous u₀)
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ ε, 0 < ε → ∃ δ > 0, ∀ t, 0 < t → t < δ →
      ∀ x : intervalDomainPoint,
        |intervalConjugateDuhamelMapM p u₀ D.u t x - u₀ x| < ε := by
  intro ε hε
  set C_Q : ℝ := D.M ^ p.m * (Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * D.M ^ p.γ)))
  have hCQ : 0 ≤ C_Q := by
    dsimp [C_Q]
    exact mul_nonneg (Real.rpow_nonneg D.hM.le _)
      (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num)
          (mul_nonneg p.hν.le (Real.rpow_nonneg D.hM.le _))))
  set C_L : ℝ := D.M * (p.a + p.b * D.M ^ p.α)
  have hCL : 0 ≤ C_L := by
    dsimp [C_L]
    exact mul_nonneg D.hM.le
      (add_nonneg p.ha
        (mul_nonneg p.hb (Real.rpow_nonneg D.hM.le _)))
  set A : ℝ := 2 * |p.χ₀| * heatGradientLinftyLinftyConstant * C_Q
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg p.χ₀))
        heatGradientLinftyLinftyConstant_nonneg) hCQ
  obtain ⟨δS, hδS, hSclose⟩ :=
    Chemotaxis.IntervalPicardIterateInitialApproach.semigroup_initialApproach
      p hu₀_cont (ε / 2) (by linarith)
  obtain ⟨δD, hδD, hDsmall⟩ :=
    exists_small_contraction_time_target hA hCL
      (show 0 < ε / 2 by linarith)
  refine ⟨min (min δS δD) D.T, lt_min (lt_min hδS hδD) D.hT, ?_⟩
  intro t ht htδ x
  have htδS : t < δS :=
    lt_of_lt_of_le htδ ((min_le_left _ _).trans (min_le_left _ _))
  have htδD : t < δD :=
    lt_of_lt_of_le htδ ((min_le_left _ _).trans (min_le_right _ _))
  have htT : t ≤ D.T :=
    (le_of_lt htδ).trans (min_le_right _ _)
  have hbound_t : ∀ s, 0 < s → s ≤ t → ∀ y, |D.u s y| ≤ D.M :=
    fun s hs hst ↦ D.hbound s hs (hst.trans htT)
  have hfloor_t : ∀ s, 0 < s → s ≤ t → ∀ y, D.c ≤ D.u s y :=
    fun s hs hst ↦ D.hfloor s hs (hst.trans htT)
  have hcont_t : HasContinuousSlices t D.u :=
    fun s hs hst ↦ D.hcont s hs (hst.trans htT)
  have hQbound : ∀ s, 0 < s → s ≤ t → ∀ y,
      |chemFluxMLifted p (D.u s) y| ≤ C_Q := by
    intro s hs hst y
    exact chemFluxMLifted_abs_le_of_pos_slice p D.hc D.floor_le_bound
      (hbound_t s hs hst) (hfloor_t s hs hst) (hcont_t s hs hst) y
  have hLbound : ∀ s, 0 < s → s ≤ t → ∀ y,
      |logisticLifted p (D.u s) y| ≤ C_L := by
    intro s hs hst y
    exact Chemotaxis.IntervalDomainExistence.intervalLogisticSource_lift_abs_bound
      p D.hM (hbound_t s hs hst) y
  have hchem :
      |∫ s in (0 : ℝ)..t, intervalConjugateKernelOperator (t - s)
          (chemFluxMLifted p (D.u s)) x.1| ≤
        heatGradientLinftyLinftyConstant * (2 * Real.sqrt t) * C_Q :=
    conjugateMDuhamel_sup_bound_of_positive_cone_univ
      p D.hc D.floor_le_bound hCQ hbound_t hfloor_t hcont_t hQbound
        ht le_rfl x
  have hval :
      |∫ s in (0 : ℝ)..t, intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) x.1| ≤ t * C_L :=
    valueDuhamel_sup_bound_of_ball p D.hM hCL hbound_t hLbound ht le_rfl x
  have hcorr :
      |(-p.χ₀) * (∫ s in (0 : ℝ)..t,
          intervalConjugateKernelOperator (t - s)
            (chemFluxMLifted p (D.u s)) x.1) +
        ∫ s in (0 : ℝ)..t,
          intervalFullSemigroupOperator (t - s)
            (logisticLifted p (D.u s)) x.1| ≤
        A * Real.sqrt t + C_L * t := by
    calc
      _ ≤ |(-p.χ₀) * (∫ s in (0 : ℝ)..t,
            intervalConjugateKernelOperator (t - s)
              (chemFluxMLifted p (D.u s)) x.1)| +
          |∫ s in (0 : ℝ)..t,
            intervalFullSemigroupOperator (t - s)
              (logisticLifted p (D.u s)) x.1| := abs_add_le _ _
      _ ≤ |p.χ₀| *
            (heatGradientLinftyLinftyConstant * (2 * Real.sqrt t) * C_Q) +
          t * C_L := by
        simpa [abs_mul, abs_neg] using
          add_le_add (mul_le_mul_of_nonneg_left hchem (abs_nonneg p.χ₀)) hval
      _ = A * Real.sqrt t + C_L * t := by
        dsimp [A]
        ring
  have hcorr_small : A * Real.sqrt t + C_L * t < ε / 2 := by
    have hsqrt : Real.sqrt t ≤ Real.sqrt δD :=
      Real.sqrt_le_sqrt htδD.le
    have hA' := mul_le_mul_of_nonneg_left hsqrt hA
    have hL' := mul_le_mul_of_nonneg_left htδD.le hCL
    linarith
  have hS := hSclose t ht htδS x
  dsimp [intervalConjugateDuhamelMapM]
  calc
    |intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1 +
          (-p.χ₀) * (∫ s in (0 : ℝ)..t,
            intervalConjugateKernelOperator (t - s)
              (chemFluxMLifted p (D.u s)) x.1) +
          (∫ s in (0 : ℝ)..t,
            intervalFullSemigroupOperator (t - s)
              (logisticLifted p (D.u s)) x.1) - u₀ x|
        = |(intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1 - u₀ x) +
            ((-p.χ₀) * (∫ s in (0 : ℝ)..t,
              intervalConjugateKernelOperator (t - s)
                (chemFluxMLifted p (D.u s)) x.1) +
            ∫ s in (0 : ℝ)..t,
              intervalFullSemigroupOperator (t - s)
                (logisticLifted p (D.u s)) x.1)| := by congr 1; ring
    _ ≤ |intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1 - u₀ x| +
          |(-p.χ₀) * (∫ s in (0 : ℝ)..t,
              intervalConjugateKernelOperator (t - s)
                (chemFluxMLifted p (D.u s)) x.1) +
            ∫ s in (0 : ℝ)..t,
              intervalFullSemigroupOperator (t - s)
                (logisticLifted p (D.u s)) x.1| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hS (hcorr.trans_lt hcorr_small)
    _ = ε := by ring
