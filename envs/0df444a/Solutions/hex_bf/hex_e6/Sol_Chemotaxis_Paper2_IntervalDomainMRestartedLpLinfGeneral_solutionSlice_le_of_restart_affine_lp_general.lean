-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral.solutionSlice_le_of_restart_affine_lp_general
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:33:16.531865+00:00
-- url     : https://prove2.me/submissions/f9c81ab5-5709-4dd6-8ec4-7ce21b5471b9

import Definitions.hex_59.hex_fd.Def_Chemotaxis_PDE_RestartedMildSmoothing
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
import Mathlib.Analysis.Convex.Integral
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
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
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
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Theorems.hex_06.hex_d2.Thm_Chemotaxis_Paper2_IntervalDomainMRestartedLpLinfGeneral_restartFluxM_lq_root_le_of_lp
import Theorems.hex_b8.hex_96.Thm_Chemotaxis_Paper2_IntervalDomainRestartedLpLinfConstruction_restartLogisticDuhamelM_le_of_lp
import Theorems.hex_e8.hex_f2.Thm_Chemotaxis_Paper2_IntervalDomainRestartedLpLinf_intervalConjugateKernelOperator_Lp_integral_le

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Rewrite a subtype power integral as the corresponding lift power integral. -/
theorem intervalDomain_integral_rpow_eq_lift_integral
    {q : ℝ} {f : intervalDomain.Point → ℝ} :
    intervalDomain.integral (fun x => f x ^ q) =
      ∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q := by
  change (∫ y in (0 : ℝ)..1,
      intervalDomainLift (fun x : intervalDomain.Point => f x ^ q) y) =
    ∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q
  refine intervalIntegral.integral_congr ?_
  intro y hy
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hy
  simp [intervalDomainLift, hyIcc]
end Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem solution_lift_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) x := by
  intro x hx
  exact (u_pos hsol ht.1 ht.2 ⟨x, hx⟩).trans_eq
    (intervalDomainLift_apply_of_mem (u t) hx).symm
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainRestartedLpLinf
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.FullKernelCosineExpansion
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.Paper2
open Chemotaxis.HeatKernelGradientEstimates
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem summable_exp_neg_int_sq :
    Summable (fun n : ℤ => Real.exp (-(n : ℝ) ^ 2)) := by
  have hpi2 : 0 < (1 / Real.pi ^ 2 : ℝ) := by positivity
  convert expWeightSummable (1 / Real.pi ^ 2) hpi2 using 1
  ext n
  congr 1
  field_simp [Real.pi_ne_zero]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem thetaOne_nonneg : 0 ≤ thetaOne := by
  exact tsum_nonneg fun _ => Real.exp_nonneg _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem expWeightTrace_le_short
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (∑' n : ℤ, Real.exp (-t * ((n : ℝ) * Real.pi) ^ 2)) ≤
      (thetaOne / Real.sqrt Real.pi) * t ^ (-(1 / 2 : ℝ)) := by
  have hpit : 0 < Real.pi * t := mul_pos Real.pi_pos ht
  have hpoisson := Real.tsum_exp_neg_mul_int_sq hpit
  have hleft :
      (∑' n : ℤ, Real.exp (-t * ((n : ℝ) * Real.pi) ^ 2)) =
        ∑' n : ℤ, Real.exp (-Real.pi * (Real.pi * t) * (n : ℝ) ^ 2) := by
    apply tsum_congr
    intro n
    congr 1
    ring
  have hone_inv : (1 : ℝ) ≤ 1 / t := by
    exact (le_div_iff₀ ht).2 (by simpa using ht1)
  have hdual_term : ∀ n : ℤ,
      Real.exp (-Real.pi / (Real.pi * t) * (n : ℝ) ^ 2) ≤
        Real.exp (-(n : ℝ) ^ 2) := by
    intro n
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    have hcoef : -Real.pi / (Real.pi * t) = -(1 / t) := by
      field_simp [Real.pi_ne_zero, ne_of_gt ht]
    rw [hcoef]
    nlinarith
  have hdual_sum :
      (∑' n : ℤ, Real.exp (-Real.pi / (Real.pi * t) * (n : ℝ) ^ 2)) ≤
        thetaOne := by
    dsimp [thetaOne]
    exact Summable.tsum_le_tsum hdual_term
      ((summable_exp_neg_int_sq).of_nonneg_of_le
        (fun _ => Real.exp_nonneg _) hdual_term)
      summable_exp_neg_int_sq
  rw [hleft, hpoisson]
  have hfactor : 0 ≤ (1 : ℝ) / (Real.pi * t) ^ (1 / 2 : ℝ) := by positivity
  calc
    1 / (Real.pi * t) ^ (1 / 2 : ℝ) *
          (∑' n : ℤ, Real.exp (-Real.pi / (Real.pi * t) * (n : ℝ) ^ 2))
        ≤ 1 / (Real.pi * t) ^ (1 / 2 : ℝ) * thetaOne :=
      mul_le_mul_of_nonneg_left hdual_sum hfactor
    _ = (thetaOne / Real.sqrt Real.pi) * t ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le]
      have hsqrtpi : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
      have hsqrtt : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
      rw [Real.rpow_neg (by positivity : 0 ≤ t), ← Real.sqrt_eq_rpow]
      field_simp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem fullHeatShortConstant_nonneg : 0 ≤ fullHeatShortConstant := by
  exact div_nonneg thetaOne_nonneg (Real.sqrt_nonneg _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalNeumannFullKernel_abs_le_short
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (x y : ℝ) :
    |intervalNeumannFullKernel t x y| ≤
      fullHeatShortConstant * t ^ (-(1 / 2 : ℝ)) := by
  let a : ℤ → ℝ := fun n =>
    Real.exp (-t * ((n : ℝ) * Real.pi) ^ 2) *
      (Real.cos ((n : ℝ) * Real.pi * x) *
        Real.cos ((n : ℝ) * Real.pi * y))
  let b : ℤ → ℝ := fun n =>
    Real.exp (-t * ((n : ℝ) * Real.pi) ^ 2)
  have hb : Summable b := by
    simpa [b] using expWeightSummable t ht
  have hab : ∀ n, ‖a n‖ ≤ b n := by
    intro n
    dsimp [a, b]
    rw [abs_mul,
      abs_of_pos (Real.exp_pos _), abs_mul]
    have hcos : |Real.cos ((n : ℝ) * Real.pi * x)| *
        |Real.cos ((n : ℝ) * Real.pi * y)| ≤ 1 := by
      nlinarith [Real.abs_cos_le_one ((n : ℝ) * Real.pi * x),
        Real.abs_cos_le_one ((n : ℝ) * Real.pi * y),
        abs_nonneg (Real.cos ((n : ℝ) * Real.pi * x)),
        abs_nonneg (Real.cos ((n : ℝ) * Real.pi * y))]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hcos
  have ha_norm : Summable (fun n => ‖a n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hab hb
  rw [intervalNeumannFullKernel_eq_cosineKernel_of_pos t ht x y]
  change |∑' n, a n| ≤ _
  calc
    |∑' n, a n| = ‖∑' n, a n‖ := by rw [Real.norm_eq_abs]
    _ ≤ ∑' n, ‖a n‖ := norm_tsum_le_tsum_norm ha_norm
    _ ≤ ∑' n, b n := ha_norm.tsum_le_tsum hab hb
    _ ≤ fullHeatShortConstant * t ^ (-(1 / 2 : ℝ)) := by
      simpa [b, fullHeatShortConstant] using expWeightTrace_le_short ht ht1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalNeumannFullKernel_Lr_norm_le_short
    {t r p : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hrp : r.HolderConjugate p) (x : ℝ) :
    (∫ y, ‖intervalNeumannFullKernel t x y‖ ^ r ∂ intervalMeasure 1) ^
        (1 / r) ≤
      (fullHeatShortConstant * t ^ (-(1 / 2 : ℝ))) ^ (1 / p) := by
  let A : ℝ := fullHeatShortConstant * t ^ (-(1 / 2 : ℝ))
  have hA : 0 ≤ A := mul_nonneg fullHeatShortConstant_nonneg
    (Real.rpow_nonneg ht.le _)
  have hKnonneg : ∀ y, 0 ≤ intervalNeumannFullKernel t x y :=
    fun y => intervalNeumannFullKernel_nonneg ht x y
  have hKbound : ∀ y, intervalNeumannFullKernel t x y ≤ A := by
    intro y
    simpa [A, abs_of_nonneg (hKnonneg y)] using
      intervalNeumannFullKernel_abs_le_short ht ht1 x y
  have hKint : Integrable (fun y => intervalNeumannFullKernel t x y)
      (intervalMeasure 1) :=
    intervalNeumannFullKernel_integrable ht x
  have hright : Integrable
      (fun y => A ^ (r - 1) * intervalNeumannFullKernel t x y)
      (intervalMeasure 1) := hKint.const_mul (A ^ (r - 1))
  have hpow : ∀ y,
      ‖intervalNeumannFullKernel t x y‖ ^ r ≤
        A ^ (r - 1) * intervalNeumannFullKernel t x y := by
    intro y
    let k := intervalNeumannFullKernel t x y
    have hk : 0 ≤ k := hKnonneg y
    have hkle : k ≤ A := hKbound y
    have hr1 : 0 ≤ r - 1 := hrp.sub_one_pos.le
    have hkpow : k ^ r = k ^ (r - 1) * k := by
      calc
        k ^ r = k ^ ((r - 1) + 1) := by ring_nf
        _ = k ^ (r - 1) * k ^ (1 : ℝ) :=
          Real.rpow_add_of_nonneg hk hr1 zero_le_one
        _ = k ^ (r - 1) * k := by rw [Real.rpow_one]
    rw [Real.norm_eq_abs, abs_of_nonneg hk, hkpow]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hk hkle hr1) hk
  have hintle :
      ∫ y, ‖intervalNeumannFullKernel t x y‖ ^ r ∂ intervalMeasure 1 ≤
        A ^ (r - 1) := by
    calc
      ∫ y, ‖intervalNeumannFullKernel t x y‖ ^ r ∂ intervalMeasure 1 ≤
          ∫ y, A ^ (r - 1) * intervalNeumannFullKernel t x y
            ∂ intervalMeasure 1 := by
        apply MeasureTheory.integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun y =>
            Real.rpow_nonneg (norm_nonneg _) r
        · exact hright
        · exact Filter.Eventually.of_forall hpow
      _ = A ^ (r - 1) *
          ∫ y, intervalNeumannFullKernel t x y ∂ intervalMeasure 1 := by
        rw [MeasureTheory.integral_const_mul]
      _ = A ^ (r - 1) := by
        rw [intervalNeumannFullKernel_intervalMeasure_integral_eq_one ht x,
          mul_one]
  have hleft : 0 ≤
      ∫ y, ‖intervalNeumannFullKernel t x y‖ ^ r ∂ intervalMeasure 1 :=
    integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) r
  have hroot := Real.rpow_le_rpow hleft hintle hrp.one_div_pos.le
  have hexp : (r - 1) * (1 / r) = 1 / p := by
    have h := hrp.inv_add_inv_eq_one
    field_simp [hrp.ne_zero, hrp.symm.ne_zero] at h ⊢
    linarith
  calc
    (∫ y, ‖intervalNeumannFullKernel t x y‖ ^ r ∂ intervalMeasure 1) ^
          (1 / r) ≤ (A ^ (r - 1)) ^ (1 / r) := hroot
    _ = A ^ (1 / p) := by
      rw [← Real.rpow_mul hA, hexp]
    _ = (fullHeatShortConstant * t ^ (-(1 / 2 : ℝ))) ^ (1 / p) := rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalFullSemigroupOperator_abs_le_Lp_short
    {t r p : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hrp : r.HolderConjugate p) {f : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (intervalMeasure 1)) (x : ℝ) :
    |intervalFullSemigroupOperator t f x| ≤
      (fullHeatShortConstant * t ^ (-(1 / 2 : ℝ))) ^ (1 / p) *
        (∫ y, ‖f y‖ ^ p ∂ intervalMeasure 1) ^ (1 / p) := by
  let A : ℝ := fullHeatShortConstant * t ^ (-(1 / 2 : ℝ))
  have hA : 0 ≤ A := mul_nonneg fullHeatShortConstant_nonneg
    (Real.rpow_nonneg ht.le _)
  have hKmeas : AEStronglyMeasurable
      (fun y => intervalNeumannFullKernel t x y) (intervalMeasure 1) :=
    (continuousOn_intervalNeumannFullKernel_snd ht x).aestronglyMeasurable
      measurableSet_Icc
  have hKmem : MemLp (fun y => intervalNeumannFullKernel t x y)
      (ENNReal.ofReal r) (intervalMeasure 1) := by
    apply MemLp.of_bound hKmeas A
    exact Filter.Eventually.of_forall fun y => by
      simpa [A, Real.norm_eq_abs] using
        intervalNeumannFullKernel_abs_le_short ht ht1 x y
  have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
    (μ := intervalMeasure 1)
    (f := fun y => intervalNeumannFullKernel t x y)
    (g := f) hrp hKmem hf
  unfold intervalFullSemigroupOperator
  calc
    |∫ y, intervalNeumannFullKernel t x y * f y ∂ intervalMeasure 1| =
        ‖∫ y, intervalNeumannFullKernel t x y * f y ∂ intervalMeasure 1‖ := by
      rw [Real.norm_eq_abs]
    _ ≤ ∫ y, ‖intervalNeumannFullKernel t x y * f y‖ ∂ intervalMeasure 1 :=
      norm_integral_le_integral_norm _
    _ = ∫ y, ‖intervalNeumannFullKernel t x y‖ * ‖f y‖
          ∂ intervalMeasure 1 := by
      congr 1
      ext y
      rw [norm_mul]
    _ ≤ (∫ y, ‖intervalNeumannFullKernel t x y‖ ^ r ∂ intervalMeasure 1) ^
          (1 / r) *
        (∫ y, ‖f y‖ ^ p ∂ intervalMeasure 1) ^ (1 / p) := hholder
    _ ≤ A ^ (1 / p) *
        (∫ y, ‖f y‖ ^ p ∂ intervalMeasure 1) ^ (1 / p) := by
      exact mul_le_mul_of_nonneg_right
        (intervalNeumannFullKernel_Lr_norm_le_short ht ht1 hrp x)
        (Real.rpow_nonneg (integral_nonneg fun y =>
          Real.rpow_nonneg (norm_nonneg _) p) _)
    _ = (fullHeatShortConstant * t ^ (-(1 / 2 : ℝ))) ^ (1 / p) *
        (∫ y, ‖f y‖ ^ p ∂ intervalMeasure 1) ^ (1 / p) := rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalConjugateKernelOperator_abs_le_Lp_short_half
    {t r p : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hrp : r.HolderConjugate p)
    {f : ℝ → ℝ} (hfcont : Continuous f)
    (hfint : Integrable f (intervalMeasure 1))
    {Cf : ℝ} (hCf : 0 ≤ Cf) (hfbound : ∀ y, |f y| ≤ Cf)
    (hf : MemLp f (ENNReal.ofReal p) (intervalMeasure 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |intervalConjugateKernelOperator t f x| ≤
      (fullHeatShortConstant * (t / 2) ^ (-(1 / 2 : ℝ))) ^ (1 / p) *
        (heatGradientLinftyLinftyConstant *
          (t / 2) ^ (-(1 / 2 : ℝ))) *
        (∫ y, ‖f y‖ ^ p ∂ intervalMeasure 1) ^ (1 / p) := by
  have _ := hCf
  let a : ℝ := t / 2
  let A : ℝ := heatGradientLinftyLinftyConstant * a ^ (-(1 / 2 : ℝ))
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have hA : 0 ≤ A := mul_nonneg heatGradientLinftyLinftyConstant_nonneg
    (Real.rpow_nonneg ha.le _)
  have hBcont : Continuous
      (fun y => intervalConjugateKernelOperator a f y) := by
    have hBdiff : Differentiable ℝ
        (fun y => intervalConjugateKernelOperator a f y) := fun y =>
      (intervalConjugateKernelOperator_hasDerivAt ha hfint hfbound y).differentiableAt
    exact hBdiff.continuous
  have hBbound : ∀ y,
      |intervalConjugateKernelOperator a f y| ≤ A * Cf := by
    intro y
    simpa [A] using intervalConjugateKernelOperator_abs_le ha hfint hfbound y
  have hBmem : MemLp (fun y => intervalConjugateKernelOperator a f y)
      (ENNReal.ofReal p) (intervalMeasure 1) := by
    apply MemLp.of_bound hBcont.aestronglyMeasurable (A * Cf)
    exact Filter.Eventually.of_forall fun y => by
      simpa [Real.norm_eq_abs] using hBbound y
  have hcomp := intervalFullSemigroupOperator_comp_conjugateKernel
    ha ha hfcont hfint hfbound hx
  have hheat := intervalFullSemigroupOperator_abs_le_Lp_short
    ha ha1 hrp hBmem x
  have hI0 : 0 ≤
      ∫ y, ‖intervalConjugateKernelOperator a f y‖ ^ p
        ∂ intervalMeasure 1 :=
    integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) p
  have hJ0 : 0 ≤ ∫ y, ‖f y‖ ^ p ∂ intervalMeasure 1 :=
    integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) p
  have hLp := intervalConjugateKernelOperator_Lp_integral_le ha hrp hf
  have hroot := Real.rpow_le_rpow hI0 hLp hrp.symm.one_div_nonneg
  have hAp : (A ^ p * ∫ y, ‖f y‖ ^ p ∂ intervalMeasure 1) ^ (1 / p) =
      A * (∫ y, ‖f y‖ ^ p ∂ intervalMeasure 1) ^ (1 / p) := by
    have hApos : 0 < A := by
      dsimp [A, heatGradientLinftyLinftyConstant]
      positivity
    rw [Real.mul_rpow (Real.rpow_nonneg hA p) hJ0,
      ← Real.rpow_mul hA]
    have hexp : p * (1 / p) = 1 := by
      field_simp [hrp.symm.ne_zero]
    rw [hexp, Real.rpow_one]
  have hroot' :
      (∫ y, ‖intervalConjugateKernelOperator a f y‖ ^ p
          ∂ intervalMeasure 1) ^ (1 / p) ≤
        A * (∫ y, ‖f y‖ ^ p ∂ intervalMeasure 1) ^ (1 / p) := by
    exact hroot.trans_eq hAp
  rw [show a + a = t by dsimp [a]; ring] at hcomp
  rw [← hcomp]
  calc
    |intervalFullSemigroupOperator a
        (fun y => intervalConjugateKernelOperator a f y) x| ≤
      (fullHeatShortConstant * a ^ (-(1 / 2 : ℝ))) ^ (1 / p) *
        (∫ y, ‖intervalConjugateKernelOperator a f y‖ ^ p
          ∂ intervalMeasure 1) ^ (1 / p) := hheat
    _ ≤ (fullHeatShortConstant * a ^ (-(1 / 2 : ℝ))) ^ (1 / p) *
        (A * (∫ y, ‖f y‖ ^ p ∂ intervalMeasure 1) ^ (1 / p)) :=
      mul_le_mul_of_nonneg_left hroot'
        (Real.rpow_nonneg
          (mul_nonneg fullHeatShortConstant_nonneg
            (Real.rpow_nonneg ha.le _)) _)
    _ = (fullHeatShortConstant * (t / 2) ^ (-(1 / 2 : ℝ))) ^ (1 / p) *
        (heatGradientLinftyLinftyConstant *
          (t / 2) ^ (-(1 / 2 : ℝ))) *
        (∫ y, ‖f y‖ ^ p ∂ intervalMeasure 1) ^ (1 / p) := by
      dsimp [a, A]
      ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem conjugateLpLinftyTheta_lt_one {p : ℝ} (hp : 1 < p) :
    conjugateLpLinftyTheta p < 1 := by
  simp only [conjugateLpLinftyTheta]
  have h2p : 2 < 2 * p := by linarith
  have hinv : 1 / (2 * p) < 1 / 2 := by
    exact one_div_lt_one_div_of_lt (by norm_num) h2p
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalIntegrable_sub_rpow_neg_conjugateTheta
    {p r : ℝ} (hp : 1 < p) :
    IntervalIntegrable
      (fun s : ℝ => (r - s) ^ (-conjugateLpLinftyTheta p))
      volume 0 r := by
  have h0 : IntervalIntegrable
      (fun x : ℝ => x ^ (-conjugateLpLinftyTheta p)) volume 0 r :=
    Chemotaxis.PDE.rpow_neg_intervalIntegrable
      (conjugateLpLinftyTheta_lt_one hp)
  simpa using (h0.comp_sub_left r).symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem integral_sub_rpow_neg_conjugateTheta
    {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) :
    (∫ s in (0 : ℝ)..r,
      (r - s) ^ (-conjugateLpLinftyTheta p)) =
      r ^ (1 - conjugateLpLinftyTheta p) /
        (1 - conjugateLpLinftyTheta p) := by
  rw [intervalIntegral.integral_comp_sub_left
    (fun x : ℝ => x ^ (-conjugateLpLinftyTheta p)) r]
  simp only [sub_self, sub_zero]
  exact Chemotaxis.PDE.integral_rpow_neg
    (conjugateLpLinftyTheta_lt_one hp) hr
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem half_rpow_neg_half
    {t : ℝ} (ht : 0 < t) :
    (t / 2) ^ (-(1 / 2 : ℝ)) =
      2 ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by
  rw [Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem conjugateLpLinfty_half_factor_eq
    {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    (fullHeatShortConstant * (t / 2) ^ (-(1 / 2 : ℝ))) ^ (1 / p) *
        (heatGradientLinftyLinftyConstant *
          (t / 2) ^ (-(1 / 2 : ℝ))) =
      conjugateLpLinftyConstant p *
        t ^ (-conjugateLpLinftyTheta p) := by
  rw [half_rpow_neg_half ht]
  have hH : 0 ≤ fullHeatShortConstant * 2 ^ (1 / 2 : ℝ) :=
    mul_nonneg fullHeatShortConstant_nonneg
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
  have htneg : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
  rw [show fullHeatShortConstant *
      (2 ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) =
        (fullHeatShortConstant * 2 ^ (1 / 2 : ℝ)) *
          t ^ (-(1 / 2 : ℝ)) by ring,
    Real.mul_rpow hH htneg]
  have htpow :
      (t ^ (-(1 / 2 : ℝ))) ^ (1 / p) =
        t ^ (-(1 / (2 * p) : ℝ)) := by
    rw [← Real.rpow_mul ht.le]
    congr 1
    field_simp [ne_of_gt hp]
  rw [htpow]
  have hexp :
      t ^ (-(1 / (2 * p) : ℝ)) * t ^ (-(1 / 2 : ℝ)) =
        t ^ (-conjugateLpLinftyTheta p) := by
    rw [← Real.rpow_add ht]
    congr 1
    simp only [conjugateLpLinftyTheta]
    ring
  rw [show
    ((fullHeatShortConstant * 2 ^ (1 / 2 : ℝ)) ^ (1 / p) *
        t ^ (-(1 / (2 * p) : ℝ))) *
      (heatGradientLinftyLinftyConstant *
        (2 ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)))) =
      ((fullHeatShortConstant * 2 ^ (1 / 2 : ℝ)) ^ (1 / p) *
        (heatGradientLinftyLinftyConstant * 2 ^ (1 / 2 : ℝ))) *
      (t ^ (-(1 / (2 * p) : ℝ)) * t ^ (-(1 / 2 : ℝ))) by ring,
    hexp]
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalConjugateKernelOperator_abs_le_Lp_short
    {t r p : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hrp : r.HolderConjugate p)
    {f : ℝ → ℝ} (hfcont : Continuous f)
    (hfint : Integrable f (intervalMeasure 1))
    {Cf : ℝ} (hCf : 0 ≤ Cf) (hfbound : ∀ y, |f y| ≤ Cf)
    (hf : MemLp f (ENNReal.ofReal p) (intervalMeasure 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |intervalConjugateKernelOperator t f x| ≤
      conjugateLpLinftyConstant p *
        t ^ (-conjugateLpLinftyTheta p) *
        (∫ y, ‖f y‖ ^ p ∂ intervalMeasure 1) ^ (1 / p) := by
  rw [← conjugateLpLinfty_half_factor_eq ht hrp.symm.pos]
  exact intervalConjugateKernelOperator_abs_le_Lp_short_half
    ht ht1 hrp hfcont hfint hCf hfbound hf hx
end Chemotaxis.Paper2.IntervalDomainRestartedLpLinf
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalNeumannFullKernel (intervalNeumannFullKernel intervalFullSemigroupOperator)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A continuous function which is bounded above almost everywhere on the
physical interval is bounded above at both endpoints as well. -/
theorem continuousOn_le_of_ae_le_Ioc
    {f : ℝ → ℝ} {R : ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hae : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), f x ≤ R) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ R := by
  let g : ℝ → ℝ := fun x => max (f x - R) 0
  have hgzero_Ioc : g =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 := by
    filter_upwards [hae] with x hx
    simp [g, max_eq_right (sub_nonpos.mpr hx)]
  have hgzero_Icc : g =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
    rw [← MeasureTheory.restrict_Ioc_eq_restrict_Icc]
    exact hgzero_Ioc
  have hgcont : ContinuousOn g (Icc (0 : ℝ) 1) := by
    exact continuous_max.comp_continuousOn
      ((hf.sub continuousOn_const).prodMk continuousOn_const)
  have hevery : EqOn g (fun _ : ℝ => 0) (Icc (0 : ℝ) 1) :=
    MeasureTheory.Measure.eqOn_Icc_of_ae_eq volume (by norm_num)
      hgzero_Icc hgcont continuousOn_const
  intro x hx
  have := hevery hx
  simp only [g] at this
  exact sub_nonpos.mp (max_eq_right_iff.mp this)
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval ENNReal
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinf
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.IntervalNeumannFullKernel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation (intervalDomain_integral_rpow_eq_lift_integral) in
theorem solutionLift_lp_root_le_of_lp
    {p : CM2Params} {T t P C : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hP : 1 < P)
    (hpow : intervalDomainM.integral (fun z => (u t z) ^ P) ≤ C) :
    (∫ y, ‖intervalDomainLift (u t) y‖ ^ P ∂ intervalMeasure 1) ^ (1 / P) ≤
      (C + 1) ^ (1 / P) := by
  have heq :
      (∫ y, ‖intervalDomainLift (u t) y‖ ^ P ∂ intervalMeasure 1) =
        intervalDomainM.integral (fun z => (u t z) ^ P) := by
    rw [Paper2.IntervalConjugateKernelIBP.intervalMeasure_one_integral_eq_intervalIntegral]
    change (∫ y in (0 : ℝ)..1, |intervalDomainLift (u t) y| ^ P) =
      intervalDomain.integral (fun z => (u t z) ^ P)
    erw [intervalDomain_integral_rpow_eq_lift_integral]
    apply intervalIntegral.integral_congr
    intro y hy
    have hyIcc : y ∈ Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le zero_le_one] using hy
    change |intervalDomainLift (u t) y| ^ P = intervalDomainLift (u t) y ^ P
    rw [abs_of_pos (solution_lift_pos_Icc hsol ⟨ht0, htT⟩ y hyIcc)]
  have hleft0 : 0 ≤
      ∫ y, ‖intervalDomainLift (u t) y‖ ^ P ∂ intervalMeasure 1 :=
    integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) P
  have hC : 0 ≤ C := by
    rw [heq] at hleft0
    exact hleft0.trans hpow
  have htotal :
      (∫ y, ‖intervalDomainLift (u t) y‖ ^ P ∂ intervalMeasure 1) ≤ C + 1 := by
    rw [heq]
    linarith
  exact Real.rpow_le_rpow hleft0 htotal (by positivity : 0 ≤ 1 / P)
end Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction
end
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval ENNReal
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinf
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.IntervalNeumannFullKernel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
open Chemotaxis.IntervalConjugateChemFluxIntegrable (conjugateDuhamel_intervalIntegrable_of_measurable_bound) in
/-- The faithful chemotactic Duhamel leg has an integrable B-form singularity
at exponent `Q = P / m`. -/
theorem restartChemDuhamelM_abs_le_of_lp_general
    {p : CM2Params} {T a h r P Q C : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hQ : 1 < Q) (hmQ : p.m * Q = P) (hγP : p.γ ≤ P)
    (hpower : ∀ τ, 0 < τ → τ < T →
      intervalDomainM.integral (fun z => (u τ z) ^ P) ≤ C)
    (hr : 0 < r) (hrh : r ≤ h) (hh1 : h ≤ 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |restartChemDuhamelM p a h u v r x| ≤
      conjugateLpLinftyConstant Q *
        ((2 * p.ν * (C + 1)) * (C + 1) ^ (1 / Q)) *
        (r ^ (1 - conjugateLpLinftyTheta Q) /
          (1 - conjugateLpLinftyTheta Q)) := by
  let q : ℝ → ℝ → ℝ := restartFluxM p a h u v
  let K : ℝ := (2 * p.ν * (C + 1)) * (C + 1) ^ (1 / Q)
  let B : ℝ := conjugateLpLinftyConstant Q
  have hqcont : Continuous (Function.uncurry q) := by
    simpa [q] using restartFluxM_continuous hsol ha hh hahT
  obtain ⟨Cq, hCq, hqbound⟩ :=
    exists_restartFluxM_bound hsol ha hh hahT
  have hqint : ∀ s, Integrable (q s) (intervalMeasure 1) := by
    intro s
    exact intervalMeasure_integrable_of_abs_bound
      (hqcont.uncurry_left s).measurable.aestronglyMeasurable
      (by simpa [q] using hqbound s)
  have hqmem : ∀ s, MemLp (q s) (ENNReal.ofReal Q) (intervalMeasure 1) := by
    intro s
    apply MemLp.of_bound (hqcont.uncurry_left s).aestronglyMeasurable Cq
    exact Filter.Eventually.of_forall fun y => by
      simpa [Real.norm_eq_abs, q] using hqbound s y
  have hwhole : IntervalIntegrable
      (fun s => intervalConjugateKernelOperator (r - s) (q s) x)
      volume 0 r :=
    conjugateDuhamel_intervalIntegrable_of_measurable_bound
      hr hCq hqcont.measurable hqint (by simpa [q] using hqbound)
  have henv : IntervalIntegrable
      (fun s => B * K * (r - s) ^ (-conjugateLpLinftyTheta Q))
      volume 0 r :=
    (intervalIntegrable_sub_rpow_neg_conjugateTheta hQ).const_mul (B * K)
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ r := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
  have hae : (fun s =>
      |intervalConjugateKernelOperator (r - s) (q s) x|) ≤ᵐ[volume.restrict (Icc (0 : ℝ) r)]
      (fun s => B * K * (r - s) ^ (-conjugateLpLinftyTheta Q)) := by
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [hne] with s hsr hs
    have hrs : 0 < r - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hsr)
    have hrs1 : r - s ≤ 1 := by linarith [hs.1, hrh, hh1]
    let R : ℝ := Q / (Q - 1)
    have hRQ : R.HolderConjugate Q :=
      (Real.HolderConjugate.conjExponent hQ).symm
    have hs_h : s ∈ Icc (0 : ℝ) h := ⟨hs.1, hs.2.trans hrh⟩
    have hroot := restartFluxM_lq_root_le_of_lp hsol ha hh hahT hQ hmQ hγP
      hpower hs_h
    have hroot' :
        (∫ y, ‖q s y‖ ^ Q ∂ intervalMeasure 1) ^ (1 / Q) ≤ K := by
      simpa [q, K] using hroot
    have hsmooth := intervalConjugateKernelOperator_abs_le_Lp_short
      hrs hrs1 hRQ (hqcont.uncurry_left s) (hqint s) hCq
      (by simpa [q] using hqbound s) (hqmem s) hx
    exact hsmooth.trans (by
      calc
        conjugateLpLinftyConstant Q *
            (r - s) ^ (-conjugateLpLinftyTheta Q) *
              (∫ y, ‖q s y‖ ^ Q ∂ intervalMeasure 1) ^ (1 / Q) ≤
          conjugateLpLinftyConstant Q *
            (r - s) ^ (-conjugateLpLinftyTheta Q) * K :=
          mul_le_mul_of_nonneg_left hroot'
            (mul_nonneg (by
              dsimp [conjugateLpLinftyConstant]
              exact mul_nonneg
                (Real.rpow_nonneg
                  (mul_nonneg fullHeatShortConstant_nonneg
                    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)) _)
                (mul_nonneg
                  Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
                  (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)))
              (Real.rpow_nonneg hrs.le _))
        _ = B * K * (r - s) ^ (-conjugateLpLinftyTheta Q) := by
          dsimp [B]
          ring)
  unfold restartChemDuhamelM
  calc
    |∫ s in (0 : ℝ)..r,
        intervalConjugateKernelOperator (r - s) (q s) x| ≤
        ∫ s in (0 : ℝ)..r,
          |intervalConjugateKernelOperator (r - s) (q s) x| :=
      intervalIntegral.abs_integral_le_integral_abs hr.le
    _ ≤ ∫ s in (0 : ℝ)..r,
        B * K * (r - s) ^ (-conjugateLpLinftyTheta Q) :=
      intervalIntegral.integral_mono_ae_restrict hr.le hwhole.abs henv hae
    _ = B * K *
        (r ^ (1 - conjugateLpLinftyTheta Q) /
          (1 - conjugateLpLinftyTheta Q)) := by
      rw [intervalIntegral.integral_const_mul,
        integral_sub_rpow_neg_conjugateTheta hQ hr.le]
    _ = conjugateLpLinftyConstant Q *
        ((2 * p.ν * (C + 1)) * (C + 1) ^ (1 / Q)) *
        (r ^ (1 - conjugateLpLinftyTheta Q) /
          (1 - conjugateLpLinftyTheta Q)) := by
      rfl
end Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral
end
end

open MeasureTheory Set Filter Topology
open scoped Topology Interval ENNReal
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinf
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.IntervalNeumannFullKernel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {p : CM2Params} {T a h r P Q C : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hP : 1 < P) (hQ : 1 < Q) (hmQ : p.m * Q = P)
    (hγP : p.γ ≤ P)
    (hpower : ∀ τ, 0 < τ → τ < T →
      intervalDomainM.integral (fun z => (u τ z) ^ P) ≤ C)
    (hr : 0 < r) (hrh : r ≤ h) (hh1 : h ≤ 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    intervalDomainLift (u (a + r)) x ≤
      (fullHeatShortConstant * r ^ (-(1 / 2 : ℝ))) ^ (1 / P) *
          (C + 1) ^ (1 / P) +
        |p.χ₀| *
          (conjugateLpLinftyConstant Q *
            ((2 * p.ν * (C + 1)) * (C + 1) ^ (1 / Q)) *
            (r ^ (1 - conjugateLpLinftyTheta Q) /
              (1 - conjugateLpLinftyTheta Q))) +
        p.a * fullHeatShortConstant ^ (1 / P) * (C + 1) ^ (1 / P) *
          (r ^ (1 - 1 / (2 * P)) / (1 - 1 / (2 * P))) := by
  have haT : a < T := by linarith
  have har0 : 0 < a + r := by linarith
  have harT : a + r < T := lt_of_le_of_lt (by linarith) hahT
  obtain ⟨M, hM, huM⟩ := exists_solutionLift_abs_bound hsol ⟨ha, haT⟩
  have hucont : AEStronglyMeasurable (intervalDomainLift (u a))
      (intervalMeasure 1) :=
    (Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc
      hsol ⟨ha, haT⟩).aestronglyMeasurable measurableSet_Icc
  have humem : MemLp (intervalDomainLift (u a)) (ENNReal.ofReal P)
      (intervalMeasure 1) := by
    apply MemLp.of_bound hucont M
    exact Filter.Eventually.of_forall fun y => by
      simpa [Real.norm_eq_abs] using huM y
  let R : ℝ := P / (P - 1)
  have hRP : R.HolderConjugate P :=
    (Real.HolderConjugate.conjExponent hP).symm
  have hroot0 := solutionLift_lp_root_le_of_lp hsol ha haT hP (hpower a ha haT)
  have hhom : ∀ y,
      |intervalFullSemigroupOperator r (intervalDomainLift (u a)) y| ≤
        (fullHeatShortConstant * r ^ (-(1 / 2 : ℝ))) ^ (1 / P) *
          (C + 1) ^ (1 / P) := by
    intro y
    have hhom0 := intervalFullSemigroupOperator_abs_le_Lp_short
      hr (hrh.trans hh1) hRP humem y
    exact hhom0.trans (mul_le_mul_of_nonneg_left hroot0
        (Real.rpow_nonneg
          (mul_nonneg fullHeatShortConstant_nonneg (Real.rpow_nonneg hr.le _)) _))
  have hchem : ∀ y ∈ Icc (0 : ℝ) 1,
      |restartChemDuhamelM p a h u v r y| ≤
        conjugateLpLinftyConstant Q *
          ((2 * p.ν * (C + 1)) * (C + 1) ^ (1 / Q)) *
          (r ^ (1 - conjugateLpLinftyTheta Q) /
            (1 - conjugateLpLinftyTheta Q)) := by
    intro y hy
    exact restartChemDuhamelM_abs_le_of_lp_general hsol ha hh hahT
      hQ hmQ hγP hpower hr hrh hh1 hy
  have hlog : ∀ y, restartLogisticDuhamelM p a h u r y ≤
      p.a * fullHeatShortConstant ^ (1 / P) * (C + 1) ^ (1 / P) *
        (r ^ (1 - 1 / (2 * P)) / (1 - 1 / (2 * P))) := by
    intro y
    exact restartLogisticDuhamelM_le_of_lp hsol ha hh hahT hP hpower
      hr hrh hh1 y
  have hcand : ∀ y ∈ Icc (0 : ℝ) 1,
      semigroupRestartDuhamelM p a h u v r y ≤
      (fullHeatShortConstant * r ^ (-(1 / 2 : ℝ))) ^ (1 / P) *
          (C + 1) ^ (1 / P) +
        |p.χ₀| *
          (conjugateLpLinftyConstant Q *
            ((2 * p.ν * (C + 1)) * (C + 1) ^ (1 / Q)) *
            (r ^ (1 - conjugateLpLinftyTheta Q) /
              (1 - conjugateLpLinftyTheta Q))) +
        p.a * fullHeatShortConstant ^ (1 / P) * (C + 1) ^ (1 / P) *
          (r ^ (1 - 1 / (2 * P)) / (1 - 1 / (2 * P))) := by
    intro y hy
    unfold semigroupRestartDuhamelM
    have hχ : 0 ≤ |p.χ₀| := abs_nonneg _
    have hchemMul :
        -p.χ₀ * restartChemDuhamelM p a h u v r y ≤
          |p.χ₀| * |restartChemDuhamelM p a h u v r y| := by
      calc
        _ ≤ |-p.χ₀ * restartChemDuhamelM p a h u v r y| := le_abs_self _
        _ = |p.χ₀| * |restartChemDuhamelM p a h u v r y| := by
          rw [abs_mul, abs_neg]
    nlinarith [le_abs_self
      (intervalFullSemigroupOperator r (intervalDomainLift (u a)) y),
      hhom y, hlog y, mul_le_mul_of_nonneg_left (hchem y hy) hχ]
  have haeEq := semigroupRestartDuhamelM_ae_eq_solution hsol ha hh hahT hr hrh
  have haeLe : ∀ᵐ y ∂volume.restrict (Ioc (0 : ℝ) 1),
      intervalDomainLift (u (a + r)) y ≤
        (fullHeatShortConstant * r ^ (-(1 / 2 : ℝ))) ^ (1 / P) *
            (C + 1) ^ (1 / P) +
          |p.χ₀| *
            (conjugateLpLinftyConstant Q *
              ((2 * p.ν * (C + 1)) * (C + 1) ^ (1 / Q)) *
              (r ^ (1 - conjugateLpLinftyTheta Q) /
                (1 - conjugateLpLinftyTheta Q))) +
          p.a * fullHeatShortConstant ^ (1 / P) * (C + 1) ^ (1 / P) *
            (r ^ (1 - 1 / (2 * P)) / (1 - 1 / (2 * P))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, haeEq] with y hyIoc hy
    rw [← hy]
    exact hcand y (Ioc_subset_Icc_self hyIoc)
  have hcont := Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc
    hsol ⟨har0, harT⟩
  exact continuousOn_le_of_ae_le_Ioc hcont haeLe x hx
