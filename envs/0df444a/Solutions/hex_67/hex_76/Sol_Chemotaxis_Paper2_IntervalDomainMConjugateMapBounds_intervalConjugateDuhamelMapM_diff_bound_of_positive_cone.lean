-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds.intervalConjugateDuhamelMapM_diff_bound_of_positive_cone
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:15:46.84784+00:00
-- url     : https://prove2.me/submissions/ecea580c-2cc6-457b-8da6-f426ec679db5

import Definitions.hex_40.hex_54.Def_Chemotaxis_Paper2_IntervalConjugateLogisticDiffBall
import Definitions.hex_f3.hex_96.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMapBounds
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
import Theorems.hex_ef.hex_d2.Thm_Chemotaxis_Paper2_IntervalDomainMConjugateDuhamelMap_chemFluxMLifted_diff_bound_of_pos_slice

set_option maxSynthPendingDepth 3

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
theorem chemFluxMSupConstant_nonneg
    (p : CM2Params) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ chemFluxMSupConstant p M := by
  unfold chemFluxMSupConstant
  exact mul_nonneg (Real.rpow_nonneg hM _)
    (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg hM _))))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem chemFluxMLipschitzConstant_nonneg
    (p : CM2Params) {c M : ℝ} (hc : 0 < c) (hcM : c ≤ M) :
    0 ≤ chemFluxMLipschitzConstant p c M := by
  have hM : 0 ≤ M := hc.le.trans hcM
  have hLm : 0 ≤ powerLip p.m c M := powerLip_nonneg p.hm hc hcM
  have hLγ : 0 ≤ powerLip p.γ c M := powerLip_nonneg p.hγ hc hcM
  unfold chemFluxMLipschitzConstant
  have hBG : 0 ≤ Real.sqrt (∑' k : ℕ,
      (intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * M ^ p.γ)) := by
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg hM _)))
  have hLG : 0 ≤ Real.sqrt (∑' k : ℕ,
      (intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * powerLip p.γ c M)) := by
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) (mul_nonneg p.hν.le hLγ))
  have hLR : 0 ≤ Real.sqrt (∑' k : ℕ,
      (intervalNeumannResolverWeight p k) ^ 2) *
        (2 * (p.ν * powerLip p.γ c M)) := by
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) (mul_nonneg p.hν.le hLγ))
  exact add_nonneg
    (add_nonneg (mul_nonneg hLm hBG)
      (mul_nonneg (Real.rpow_nonneg hM _) hLG))
    (mul_nonneg
      (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg hM _) hBG) p.hβ) hLR)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
open Chemotaxis.IntervalConjugateChemFluxIntegrable (conjugateDuhamel_intervalIntegrable_of_measurable_bound) in
/-- Time-integrability of the faithful flux difference on the active window. -/
theorem chemFluxMLifted_diff_duhamel_intervalIntegrable_of_positive_cone
    (p : CM2Params) {T M c D : ℝ}
    (hc : 0 < c) (hcM : c ≤ M) (hD : 0 ≤ D)
    {u w : ℝ → intervalDomainPoint → ℝ}
    (hub : ∀ s, 0 < s → s ≤ T → ∀ x, |u s x| ≤ M)
    (huf : ∀ s, 0 < s → s ≤ T → ∀ x, c ≤ u s x)
    (hwb : ∀ s, 0 < s → s ≤ T → ∀ x, |w s x| ≤ M)
    (hwf : ∀ s, 0 < s → s ≤ T → ∀ x, c ≤ w s x)
    (huc : HasContinuousSlices T u) (hwc : HasContinuousSlices T w)
    (hum : HasJointMeasurability u) (hwm : HasJointMeasurability w)
    (hQdiff : ∀ s, 0 < s → s ≤ T → ∀ y,
      |chemFluxMLifted p (u s) y - chemFluxMLifted p (w s) y| ≤ D)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (x : intervalDomainPoint) :
    IntervalIntegrable
      (fun s => intervalConjugateKernelOperator (t - s)
        (fun y => chemFluxMLifted p (u s) y - chemFluxMLifted p (w s) y) x.1)
      volume 0 t := by
  let q : ℝ → ℝ → ℝ := fun s y =>
    if 0 < s ∧ s ≤ T then
      chemFluxMLifted p (u s) y - chemFluxMLifted p (w s) y else 0
  have hq_meas : Measurable (fun z : ℝ × ℝ => q z.1 z.2) := by
    have hu := chemFluxMLifted_uncurry_measurable (p := p) (u := u) hum
    have hw := chemFluxMLifted_uncurry_measurable (p := p) (u := w) hwm
    exact Measurable.ite
      (((isOpen_Ioi.preimage continuous_fst).measurableSet).inter
        ((isClosed_Iic.preimage continuous_fst).measurableSet))
      (hu.sub hw) measurable_const
  have hq_int : ∀ s, Integrable (q s) (intervalMeasure 1) := by
    intro s
    simp only [q]
    split_ifs with hs
    · exact (chemFluxMLifted_integrable_of_pos_slice p hc hcM
        (hub s hs.1 hs.2) (huf s hs.1 hs.2) (huc s hs.1 hs.2)).sub
        (chemFluxMLifted_integrable_of_pos_slice p hc hcM
          (hwb s hs.1 hs.2) (hwf s hs.1 hs.2) (hwc s hs.1 hs.2))
    · exact integrable_zero ℝ ℝ (intervalMeasure 1)
  have hq_sup : ∀ s y, |q s y| ≤ D := by
    intro s y
    simp only [q]
    split_ifs with hs
    · exact hQdiff s hs.1 hs.2 y
    · simpa using hD
  have hcut :=
    conjugateDuhamel_intervalIntegrable_of_measurable_bound
      ht hD hq_meas hq_int hq_sup (x := x.1)
  have heq : Set.EqOn
      (fun s => intervalConjugateKernelOperator (t - s) (q s) x.1)
      (fun s => intervalConjugateKernelOperator (t - s)
        (fun y => chemFluxMLifted p (u s) y - chemFluxMLifted p (w s) y) x.1)
      (Set.uIoc 0 t) := by
    intro s hs
    rw [Set.uIoc_of_le ht.le] at hs
    have hqs : q s =
        fun y => chemFluxMLifted p (u s) y - chemFluxMLifted p (w s) y := by
      funext y
      simp only [q, if_pos (And.intro hs.1 (hs.2.trans htT))]
    change intervalConjugateKernelOperator (t - s) (q s) x.1 =
      intervalConjugateKernelOperator (t - s)
        (fun y => chemFluxMLifted p (u s) y - chemFluxMLifted p (w s) y) x.1
    rw [hqs]
  exact hcut.congr heq
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 def endpointZero : intervalDomainPoint :=
  ⟨0, by constructor <;> norm_num⟩
end Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
end
end

open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator conjugateDuhamel_sup_bound conjugateDuhamel_diff_sup_bound)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz (powerLip powerLip_nonneg)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution
    (p : CM2Params) {u₀ : intervalDomainPoint → ℝ}
    {T M c CL d : ℝ}
    (hT : 0 < T) (hc : 0 < c) (hcM : c ≤ M)
    (hCL : 0 ≤ CL)
    (hCL_lip : ∀ r s : ℝ, |r| ≤ M → |s| ≤ M →
      |r * (p.a - p.b * r ^ p.α) - s * (p.a - p.b * s ^ p.α)| ≤
        CL * |r - s|)
    {u w : ℝ → intervalDomainPoint → ℝ}
    (hub : ∀ s, 0 < s → s ≤ T → ∀ x, |u s x| ≤ M)
    (huf : ∀ s, 0 < s → s ≤ T → ∀ x, c ≤ u s x)
    (hwb : ∀ s, 0 < s → s ≤ T → ∀ x, |w s x| ≤ M)
    (hwf : ∀ s, 0 < s → s ≤ T → ∀ x, c ≤ w s x)
    (huc : HasContinuousSlices T u) (hwc : HasContinuousSlices T w)
    (hum : HasJointMeasurability u) (hwm : HasJointMeasurability w)
    (hd : ∀ s, 0 < s → s ≤ T → ∀ x, |u s x - w s x| ≤ d)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (x : intervalDomainPoint) :
    |intervalConjugateDuhamelMapM p u₀ u t x -
        intervalConjugateDuhamelMapM p u₀ w t x| ≤
      (|p.χ₀| * (heatGradientLinftyLinftyConstant * (2 * Real.sqrt T) *
          chemFluxMLipschitzConstant p c M) + T * CL) * d := by
  have hM : 0 < M := hc.trans_le hcM
  have hd_nn : 0 ≤ d :=
    (abs_nonneg _).trans (hd T hT le_rfl endpointZero)
  have hCQ_nn : 0 ≤ chemFluxMLipschitzConstant p c M :=
    chemFluxMLipschitzConstant_nonneg p hc hcM
  have hCQsup_nn : 0 ≤ chemFluxMSupConstant p M :=
    chemFluxMSupConstant_nonneg p hM.le
  have hq_diff : ∀ s, 0 < s → s ≤ T → ∀ y,
      |chemFluxMLifted p (u s) y - chemFluxMLifted p (w s) y| ≤
        chemFluxMLipschitzConstant p c M * d := by
    intro s hs hsT y
    simpa [chemFluxMLipschitzConstant] using
      chemFluxMLifted_diff_bound_of_pos_slice p hc hcM hd_nn
        (hub s hs hsT) (huf s hs hsT) (huc s hs hsT)
        (hwb s hs hsT) (hwf s hs hsT) (hwc s hs hsT)
        (hd s hs hsT) y
  have hq_int_diff : ∀ s, 0 < s → s ≤ T → Integrable
      (fun y => chemFluxMLifted p (u s) y - chemFluxMLifted p (w s) y)
      (intervalMeasure 1) := by
    intro s hs hsT
    exact (chemFluxMLifted_integrable_of_pos_slice p hc hcM
      (hub s hs hsT) (huf s hs hsT) (huc s hs hsT)).sub
      (chemFluxMLifted_integrable_of_pos_slice p hc hcM
        (hwb s hs hsT) (hwf s hs hsT) (hwc s hs hsT))
  have hQsup : ∀ (z : ℝ → intervalDomainPoint → ℝ),
      (∀ s, 0 < s → s ≤ T → ∀ y, |z s y| ≤ M) →
      (∀ s, 0 < s → s ≤ T → ∀ y, c ≤ z s y) →
      HasContinuousSlices T z →
      ∀ s, 0 < s → s ≤ T → ∀ y,
        |chemFluxMLifted p (z s) y| ≤ chemFluxMSupConstant p M := by
    intro z hzb hzf hzc s hs hsT y
    simpa [chemFluxMSupConstant] using
      chemFluxMLifted_abs_le_of_pos_slice p hc hcM
        (hzb s hs hsT) (hzf s hs hsT) (hzc s hs hsT) y
  have hkernel : ∀ (z : ℝ → intervalDomainPoint → ℝ),
      (∀ s, 0 < s → s ≤ T → ∀ y, |z s y| ≤ M) →
      (∀ s, 0 < s → s ≤ T → ∀ y, c ≤ z s y) →
      HasContinuousSlices T z →
      ∀ s, 0 < s → s ≤ T → Integrable
        (fun y => deriv (fun y' => intervalNeumannFullKernel (t - s) x.1 y') y *
          chemFluxMLifted p (z s) y) (intervalMeasure 1) := by
    intro z hzb hzf hzc s hs hsT
    have hKint : Integrable
        (fun y => deriv (fun y' => intervalNeumannFullKernel (t - s) x.1 y') y)
        (intervalMeasure 1) := by
      by_cases hts : 0 < t - s
      · simp only [intervalMeasure, Chemotaxis.IntervalDomain.intervalSet]
        exact (Chemotaxis.IntervalNeumannFullKernel.continuousOn_deriv_intervalNeumannFullKernel_snd
          hts x.1).integrableOn_Icc
      · have hk : (fun y' : ℝ => intervalNeumannFullKernel (t - s) x.1 y') =
            fun _ : ℝ => 0 := by
          funext y'
          simp only [intervalNeumannFullKernel]
          have hseries : (fun k : ℤ =>
              heatKernel (t - s) (x.1 - y' + 2 * (k : ℝ)) +
                heatKernel (t - s) (x.1 + y' + 2 * (k : ℝ))) =
              fun _ : ℤ => 0 := by
            funext k
            rw [Chemotaxis.IntervalNeumannFullKernel.heatKernel_of_nonpos (not_lt.mp hts),
              Chemotaxis.IntervalNeumannFullKernel.heatKernel_of_nonpos (not_lt.mp hts),
              add_zero]
          rw [hseries]
          exact tsum_zero
        simp [hk]
    have hQint := chemFluxMLifted_integrable_of_pos_slice p hc hcM
      (hzb s hs hsT) (hzf s hs hsT) (hzc s hs hsT)
    exact hKint.mul_bdd hQint.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        simpa [Real.norm_eq_abs] using hQsup z hzb hzf hzc s hs hsT y)
  have hBu := chemFluxMLifted_duhamel_intervalIntegrable_of_positive_cone
    p hc hcM hCQsup_nn hub huf huc hum (hQsup u hub huf huc) ht htT x
  have hBw := chemFluxMLifted_duhamel_intervalIntegrable_of_positive_cone
    p hc hcM hCQsup_nn hwb hwf hwc hwm (hQsup w hwb hwf hwc) ht htT x
  have hBdiff := chemFluxMLifted_diff_duhamel_intervalIntegrable_of_positive_cone
    p hc hcM (mul_nonneg hCQ_nn hd_nn)
      hub huf hwb hwf huc hwc hum hwm hq_diff ht htT x
  have hchem :
      |(∫ s in (0 : ℝ)..t,
          intervalConjugateKernelOperator (t - s) (chemFluxMLifted p (u s)) x.1) -
        (∫ s in (0 : ℝ)..t,
          intervalConjugateKernelOperator (t - s) (chemFluxMLifted p (w s)) x.1)| ≤
        heatGradientLinftyLinftyConstant * (2 * Real.sqrt T) *
          (chemFluxMLipschitzConstant p c M * d) := by
    rw [← intervalIntegral.integral_sub hBu hBw]
    exact conjugateDuhamel_diff_sup_bound ht htT
      (mul_nonneg hCQ_nn hd_nn) hq_diff hq_int_diff x.1
      (hkernel u hub huf huc) (hkernel w hwb hwf hwc) hBdiff
  have hnonneg_u : ∀ s, 0 < s → s ≤ T → ∀ y, 0 ≤ u s y := by
    intro s hs hsT y
    exact hc.le.trans (huf s hs hsT y)
  have hnonneg_w : ∀ s, 0 < s → s ≤ T → ∀ y, 0 ≤ w s y := by
    intro s hs hsT y
    exact hc.le.trans (hwf s hs hsT y)
  have hlog :=
    Chemotaxis.IntervalConjugateLogisticDiffBall.logistic_duhamel_diff_bound_of_ball
      p hT hM hCL hd_nn hCL_lip hub hnonneg_u hwb hnonneg_w
      huc hwc hum hwm hd ht htT x
  have hcancel :
      intervalConjugateDuhamelMapM p u₀ u t x -
          intervalConjugateDuhamelMapM p u₀ w t x =
        (-p.χ₀) *
          ((∫ s in (0 : ℝ)..t,
              intervalConjugateKernelOperator (t - s)
                (chemFluxMLifted p (u s)) x.1) -
            (∫ s in (0 : ℝ)..t,
              intervalConjugateKernelOperator (t - s)
                (chemFluxMLifted p (w s)) x.1)) +
          ((∫ s in (0 : ℝ)..t,
              intervalFullSemigroupOperator (t - s) (logisticLifted p (u s)) x.1) -
            (∫ s in (0 : ℝ)..t,
              intervalFullSemigroupOperator (t - s) (logisticLifted p (w s)) x.1)) := by
    simp only [intervalConjugateDuhamelMapM]
    ring
  rw [hcancel]
  calc
    |(-p.χ₀) *
          ((∫ s in (0 : ℝ)..t,
              intervalConjugateKernelOperator (t - s)
                (chemFluxMLifted p (u s)) x.1) -
            (∫ s in (0 : ℝ)..t,
              intervalConjugateKernelOperator (t - s)
                (chemFluxMLifted p (w s)) x.1)) +
        ((∫ s in (0 : ℝ)..t,
            intervalFullSemigroupOperator (t - s) (logisticLifted p (u s)) x.1) -
          (∫ s in (0 : ℝ)..t,
            intervalFullSemigroupOperator (t - s) (logisticLifted p (w s)) x.1))|
        ≤ |p.χ₀| *
            (heatGradientLinftyLinftyConstant * (2 * Real.sqrt T) *
              (chemFluxMLipschitzConstant p c M * d)) + T * (CL * d) := by
          calc
            _ ≤ |(-p.χ₀) *
                  ((∫ s in (0 : ℝ)..t,
                      intervalConjugateKernelOperator (t - s)
                        (chemFluxMLifted p (u s)) x.1) -
                    (∫ s in (0 : ℝ)..t,
                      intervalConjugateKernelOperator (t - s)
                        (chemFluxMLifted p (w s)) x.1))| +
                |(∫ s in (0 : ℝ)..t,
                    intervalFullSemigroupOperator (t - s)
                      (logisticLifted p (u s)) x.1) -
                  (∫ s in (0 : ℝ)..t,
                    intervalFullSemigroupOperator (t - s)
                      (logisticLifted p (w s)) x.1)| := abs_add_le _ _
            _ ≤ _ := add_le_add
              (by simpa [abs_mul] using
                mul_le_mul_of_nonneg_left hchem (abs_nonneg p.χ₀)) hlog
    _ = (|p.χ₀| * (heatGradientLinftyLinftyConstant * (2 * Real.sqrt T) *
          chemFluxMLipschitzConstant p c M) + T * CL) * d := by ring
