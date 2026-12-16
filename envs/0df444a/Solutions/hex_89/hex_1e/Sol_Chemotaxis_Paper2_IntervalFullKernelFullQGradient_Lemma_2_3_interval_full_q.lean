-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalFullKernelFullQGradient.Lemma_2_3_interval_full_q
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:02:11.731301+00:00
-- url     : https://prove2.me/submissions/9200760e-e28b-4321-a4a2-690e491549b0

import Definitions.hex_b4.hex_dc.Def_Chemotaxis_Paper2_IntervalConjugateKernelJointMeas
import Definitions.hex_4f.hex_83.Def_Chemotaxis_Paper2_IntervalFullKernelFullQGradient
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
import Mathlib.Analysis.MeanInequalitiesPow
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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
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
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Theorems.hex_e8.hex_f2.Thm_Chemotaxis_Paper2_IntervalDomainRestartedLpLinf_intervalConjugateKernelOperator_Lp_integral_le

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Chemotaxis.Paper2.IntervalFullKernelFullQGradient
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.IntervalConjugateKernelJointMeas
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinf
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A.e.-strong measurability of the full Neumann conjugate-kernel operator
for an arbitrary a.e.-strongly measurable source. -/
theorem intervalConjugateKernelOperator_aestronglyMeasurable
    {t : ℝ} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (intervalMeasure 1)) :
    AEStronglyMeasurable (intervalConjugateKernelOperator t f)
      (intervalMeasure 1) := by
  let F : ℝ × ℝ → ℝ := fun z =>
    intervalNeumannFullKernelDerivSeries t z.2 z.1 * f z.2
  have hK : Measurable (fun z : ℝ × ℝ =>
      intervalNeumannFullKernelDerivSeries t z.2 z.1) :=
    intervalNeumannFullKernelDerivSeries_joint_measurable.comp
      ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  have hF : AEStronglyMeasurable F
      ((intervalMeasure 1).prod (intervalMeasure 1)) :=
    hK.aestronglyMeasurable.mul hf.comp_snd
  have hI := hF.integral_prod_right'
  have heq : intervalConjugateKernelOperator t f =
      fun x => -∫ y, F (x, y) ∂(intervalMeasure 1) := by
    funext x
    rw [intervalConjugateKernelOperator_eq_neg_derivSeries_integral]
  rw [heq]
  exact hI.neg
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Physical same-exponent gradient estimate for every finite
`1 < q < infinity`. -/
theorem intervalConjugateKernelOperator_lpNorm_le
    {t q r : ℝ} (ht : 0 < t) (hrq : r.HolderConjugate q)
    {f : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) (intervalMeasure 1)) :
    lpNorm (intervalConjugateKernelOperator t f) (ENNReal.ofReal q)
        (intervalMeasure 1) ≤
      (heatGradientLinftyLinftyConstant * t ^ (-(1 / 2 : ℝ))) *
        lpNorm f (ENNReal.ofReal q) (intervalMeasure 1) := by
  let μ := intervalMeasure 1
  let B : ℝ → ℝ := intervalConjugateKernelOperator t f
  let A : ℝ := heatGradientLinftyLinftyConstant * t ^ (-(1 / 2 : ℝ))
  let If : ℝ := ∫ y, ‖f y‖ ^ q ∂μ
  have hq_pos : 0 < q := hrq.symm.pos
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hq_zero : ENNReal.ofReal q ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le_of_gt hq_pos
  have hq_top : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hA : 0 ≤ A := by
    exact mul_nonneg heatGradientLinftyLinftyConstant_nonneg
      (Real.rpow_nonneg ht.le _)
  have hIf : 0 ≤ If := by
    exact integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) q
  have hB_meas : AEStronglyMeasurable B μ :=
    intervalConjugateKernelOperator_aestronglyMeasurable
      hf.aestronglyMeasurable
  have hraw :
      ∫ x, |B x| ^ q ∂μ ≤ A ^ q * If := by
    simpa [B, A, If, μ] using
      intervalConjugateKernelOperator_Lp_integral_le ht hrq hf
  have hroot :
      (∫ x, ‖B x‖ ^ q ∂μ) ^ (1 / q) ≤
        (A ^ q * If) ^ (1 / q) := by
    apply Real.rpow_le_rpow
    · exact integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) q
    · simpa [Real.norm_eq_abs] using hraw
    · exact one_div_nonneg.mpr hq_pos.le
  have hfactor : (A ^ q * If) ^ (1 / q) = A * If ^ (1 / q) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hA q) hIf]
    congr 1
    rw [one_div, ← Real.rpow_mul hA q q⁻¹,
      mul_inv_cancel₀ hq_ne, Real.rpow_one]
  have hf_lp :
      lpNorm f (ENNReal.ofReal q) μ = If ^ (1 / q) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hq_zero hq_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofReal hq_pos.le]
    simp [If, μ, one_div]
  calc
    lpNorm B (ENNReal.ofReal q) μ =
        (∫ x, ‖B x‖ ^ q ∂μ) ^ (1 / q) := by
      rw [lpNorm_eq_integral_norm_rpow_toReal hq_zero hq_top hB_meas,
        ENNReal.toReal_ofReal hq_pos.le]
      simp [one_div]
    _ ≤ (A ^ q * If) ^ (1 / q) := hroot
    _ = A * If ^ (1 / q) := hfactor
    _ = A * lpNorm f (ENNReal.ofReal q) μ := by rw [hf_lp]
    _ = (heatGradientLinftyLinftyConstant * t ^ (-(1 / 2 : ℝ))) *
        lpNorm f (ENNReal.ofReal q) (intervalMeasure 1) := rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Exact scalar-factor identity for the shifted divergence operator. -/
theorem intervalShiftedFullDivergenceOperator_lpNorm
    (omega t q : ℝ) (f : ℝ → ℝ) :
    lpNorm (intervalShiftedFullDivergenceOperator omega t f)
        (ENNReal.ofReal q) (intervalMeasure 1) =
      Real.exp (-(omega * t)) *
        lpNorm (intervalConjugateKernelOperator t f)
          (ENNReal.ofReal q) (intervalMeasure 1) := by
  have h := lpNorm_const_smul (p := ENNReal.ofReal q)
    (Real.exp (-(omega * t)))
    (intervalConjugateKernelOperator t f) (intervalMeasure 1)
  have hsimpa := h;
  simp only [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] at hsimpa ⊢;
  exact hsimpa
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Shifted same-exponent gradient estimate, valid for every finite
`1 < q < infinity`. -/
theorem intervalShiftedFullDivergenceOperator_lpNorm_le
    {omega t q r : ℝ} (ht : 0 < t) (hrq : r.HolderConjugate q)
    {f : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) (intervalMeasure 1)) :
    lpNorm (intervalShiftedFullDivergenceOperator omega t f)
        (ENNReal.ofReal q) (intervalMeasure 1) ≤
      heatGradientLinftyLinftyConstant * t ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(omega * t)) *
          lpNorm f (ENNReal.ofReal q) (intervalMeasure 1) := by
  rw [intervalShiftedFullDivergenceOperator_lpNorm]
  have hgrad := intervalConjugateKernelOperator_lpNorm_le ht hrq hf
  have hexp : 0 ≤ Real.exp (-(omega * t)) := Real.exp_nonneg _
  calc
    Real.exp (-(omega * t)) *
        lpNorm (intervalConjugateKernelOperator t f)
          (ENNReal.ofReal q) (intervalMeasure 1) ≤
      Real.exp (-(omega * t)) *
        ((heatGradientLinftyLinftyConstant * t ^ (-(1 / 2 : ℝ))) *
          lpNorm f (ENNReal.ofReal q) (intervalMeasure 1)) :=
        mul_le_mul_of_nonneg_left hgrad hexp
    _ = heatGradientLinftyLinftyConstant * t ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(omega * t)) *
          lpNorm f (ENNReal.ofReal q) (intervalMeasure 1) := by ring
end Chemotaxis.Paper2.IntervalFullKernelFullQGradient
end
end

open MeasureTheory Set Filter
open scoped ENNReal Topology
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalFullKernelFullQGradient
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.IntervalConjugateKernelJointMeas
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinf
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    (omega : ℝ) :
    ∃ C > 0, ∀ q > 1, ∀ t > 0, ∀ f : ℝ → ℝ,
      MemLp f (ENNReal.ofReal q) (intervalMeasure 1) →
        lpNorm (intervalShiftedFullDivergenceOperator omega t f)
            (ENNReal.ofReal q) (intervalMeasure 1) ≤
          C * (1 + t ^ (-(1 / 2 : ℝ))) *
            Real.exp (-(omega * t)) *
              lpNorm f (ENNReal.ofReal q) (intervalMeasure 1) := by
  let C := heatGradientLinftyLinftyConstant
  have hC : 0 < C := by
    dsimp [C, heatGradientLinftyLinftyConstant]
    positivity
  refine ⟨C, hC, ?_⟩
  intro q hq t ht f hf
  let r := Real.conjExponent q
  have hrq : r.HolderConjugate q :=
    (Real.HolderConjugate.conjExponent hq).symm
  have hbase := intervalShiftedFullDivergenceOperator_lpNorm_le
    (omega := omega) ht hrq hf
  have hpow : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
  have hcore : C * t ^ (-(1 / 2 : ℝ)) ≤
      C * (1 + t ^ (-(1 / 2 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  have htail : 0 ≤
      Real.exp (-(omega * t)) *
        lpNorm f (ENNReal.ofReal q) (intervalMeasure 1) :=
    mul_nonneg (Real.exp_nonneg _) lpNorm_nonneg
  calc
    lpNorm (intervalShiftedFullDivergenceOperator omega t f)
        (ENNReal.ofReal q) (intervalMeasure 1) ≤
      C * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(omega * t)) *
        lpNorm f (ENNReal.ofReal q) (intervalMeasure 1) := hbase
    _ = (C * t ^ (-(1 / 2 : ℝ))) *
        (Real.exp (-(omega * t)) *
          lpNorm f (ENNReal.ofReal q) (intervalMeasure 1)) := by ring
    _ ≤ (C * (1 + t ^ (-(1 / 2 : ℝ)))) *
        (Real.exp (-(omega * t)) *
          lpNorm f (ENNReal.ofReal q) (intervalMeasure 1)) :=
      mul_le_mul_of_nonneg_right hcore htail
    _ = C * (1 + t ^ (-(1 / 2 : ℝ))) *
        Real.exp (-(omega * t)) *
          lpNorm f (ENNReal.ofReal q) (intervalMeasure 1) := by ring
