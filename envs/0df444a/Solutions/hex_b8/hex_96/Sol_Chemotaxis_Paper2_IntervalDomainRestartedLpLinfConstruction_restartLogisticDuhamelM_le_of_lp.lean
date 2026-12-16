-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction.restartLogisticDuhamelM_le_of_lp
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:30:02.624965+00:00
-- url     : https://prove2.me/submissions/6c5eb978-5dc3-4220-bd07-f4999a4b94e8

import Definitions.hex_11.hex_67.Def_Chemotaxis_PDE_Interval_IntervalSemigroupConeAtoms
import Definitions.hex_ba.hex_8b.Def_Chemotaxis_Paper2_IntervalDomainMPhysicalRestart
import Definitions.hex_22.hex_93.Def_Chemotaxis_Paper2_IntervalDomainRestartedLpLinf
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
open Chemotaxis.PDE
open MeasureTheory
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalSemigroupComposition
noncomputable section
namespace Chemotaxis.IntervalSemigroupConeAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Monotonicity of the full Neumann propagator for bounded measurable
inputs (kernel nonnegativity + integral monotonicity). -/
theorem intervalFullSemigroupOperator_mono_of_le
    {t : ℝ} (ht : 0 < t) {f g : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f
      (Chemotaxis.IntervalDomain.intervalMeasure 1))
    (hg_meas : AEStronglyMeasurable g
      (Chemotaxis.IntervalDomain.intervalMeasure 1))
    {Mf Mg : ℝ} (hf_bdd : ∀ y, |f y| ≤ Mf) (hg_bdd : ∀ y, |g y| ≤ Mg)
    (hfg : ∀ y, f y ≤ g y) (x : ℝ) :
    intervalFullSemigroupOperator t f x
      ≤ intervalFullSemigroupOperator t g x := by
  unfold intervalFullSemigroupOperator
  have hK_int := Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel_integrable ht x
  have hint : ∀ {h : ℝ → ℝ} {Mh : ℝ},
      AEStronglyMeasurable h (Chemotaxis.IntervalDomain.intervalMeasure 1) →
      (∀ y, |h y| ≤ Mh) →
      Integrable (fun y => intervalNeumannFullKernel t x y * h y)
        (Chemotaxis.IntervalDomain.intervalMeasure 1) := by
    intro h Mh hh_meas hh_bdd
    have hmul : Integrable (fun y => h y * intervalNeumannFullKernel t x y)
        (Chemotaxis.IntervalDomain.intervalMeasure 1) :=
      hK_int.bdd_mul hh_meas
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]; exact hh_bdd y)
    exact hmul.congr (Filter.Eventually.of_forall fun y => mul_comm _ _)
  apply integral_mono (hint hf_meas hf_bdd) (hint hg_meas hg_bdd)
  intro y
  exact mul_le_mul_of_nonneg_left (hfg y)
    (Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel_nonneg ht x y)
end Chemotaxis.IntervalSemigroupConeAtoms
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma restartField_u_pos
    {p : CM2Params} {T a h : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T) (r x : ℝ) :
    0 < restartField a h u r x := by
  have hr := restartTimeClamp_mem hh r
  have ht0 : 0 < a + restartTimeClamp h r :=
    add_pos_of_pos_of_nonneg ha hr.1
  have htT : a + restartTimeClamp h r < T :=
    lt_of_le_of_lt
      (by simpa [add_comm] using add_le_add_left hr.2 a) hahT
  have hx := clamp01_mem x
  simpa [restartField, intervalDomainLift, hx] using
    hsol.u_pos_prime ht0 htT (x := (⟨clamp01 x, hx⟩ : intervalDomainPoint))
end Chemotaxis.Paper2.IntervalDomainM
end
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
end Chemotaxis.Paper2.IntervalDomainRestartedLpLinf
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
theorem restartField_lp_root_le_of_lp
    {p : CM2Params} {T a h s P C : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hP : 1 < P)
    (hpower : ∀ τ, 0 < τ → τ < T →
      intervalDomainM.integral (fun z => (u τ z) ^ P) ≤ C)
    (hs : s ∈ Icc (0 : ℝ) h) :
    (∫ y, ‖restartField a h u s y‖ ^ P ∂ intervalMeasure 1) ^ (1 / P) ≤
      (C + 1) ^ (1 / P) := by
  have _ := hh
  let τ : ℝ := a + s
  have hτ0 : 0 < τ := by
    dsimp [τ]
    exact add_pos_of_pos_of_nonneg ha hs.1
  have hτT : τ < T := by
    dsimp [τ]
    exact lt_of_le_of_lt (by linarith [hs.2]) hahT
  have hpow := hpower τ hτ0 hτT
  have heq :
      (∫ y, ‖restartField a h u s y‖ ^ P ∂ intervalMeasure 1) =
        intervalDomainM.integral (fun z => (u τ z) ^ P) := by
    rw [Paper2.IntervalConjugateKernelIBP.intervalMeasure_one_integral_eq_intervalIntegral]
    change (∫ y in (0 : ℝ)..1, |restartField a h u s y| ^ P) =
      intervalDomain.integral (fun z => (u τ z) ^ P)
    erw [intervalDomain_integral_rpow_eq_lift_integral]
    apply intervalIntegral.integral_congr
    intro y hy
    have hyIcc : y ∈ Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le zero_le_one] using hy
    change |restartField a h u s y| ^ P = intervalDomainLift (u τ) y ^ P
    rw [restartField_eq_physical hs hyIcc,
      abs_of_pos (solution_lift_pos_Icc hsol ⟨hτ0, hτT⟩ y hyIcc)]
  have hleft0 : 0 ≤
      ∫ y, ‖restartField a h u s y‖ ^ P ∂ intervalMeasure 1 :=
    integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) P
  have hC : 0 ≤ C := by
    rw [heq] at hleft0
    exact hleft0.trans hpow
  have htotal :
      (∫ y, ‖restartField a h u s y‖ ^ P ∂ intervalMeasure 1) ≤ C + 1 := by
    rw [heq]
    linarith
  exact Real.rpow_le_rpow hleft0 htotal (by positivity : 0 ≤ 1 / P)
end Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction
end
end

open MeasureTheory Set Filter Topology
open scoped Topology Interval ENNReal
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinf
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.IntervalNeumannFullKernel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {p : CM2Params} {T a h r P C : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hP : 1 < P)
    (hpower : ∀ τ, 0 < τ → τ < T →
      intervalDomainM.integral (fun z => (u τ z) ^ P) ≤ C)
    (hr : 0 < r) (hrh : r ≤ h) (hh1 : h ≤ 1) (x : ℝ) :
    restartLogisticDuhamelM p a h u r x ≤
      p.a * fullHeatShortConstant ^ (1 / P) * (C + 1) ^ (1 / P) *
        (r ^ (1 - 1 / (2 * P)) / (1 - 1 / (2 * P))) := by
  let w : ℝ → ℝ → ℝ := restartField a h u
  let ell : ℝ → ℝ → ℝ := restartLogisticM p a h u
  obtain ⟨Mw, hMw, hwbound⟩ :=
    exists_abs_bound_of_continuous_restart_clamp hh
      (restartField_continuous hsol ha hh hahT u (Or.inl rfl))
      (restartField_clamp hh u)
  obtain ⟨Cell, hCell, hellbound⟩ :=
    exists_restartLogisticM_bound hsol ha hh hahT
  have hwcont : Continuous (Function.uncurry w) := by
    simpa [w] using restartField_continuous hsol ha hh hahT u (Or.inl rfl)
  have hellcont : Continuous (Function.uncurry ell) := by
    simpa [ell] using restartLogisticM_continuous hsol ha hh hahT
  have hellint : IntervalIntegrable
      (fun s => intervalFullSemigroupOperator (r - s) (ell s) x)
      volume 0 r :=
    Chemotaxis.IntervalDuhamelIntegrability.valueDuhamel_intervalIntegrable_of_joint_measurable
      hr hellcont.measurable hCell (by simpa [ell] using hellbound) x
  have htheta : 1 / (2 * P) < 1 := by
    have : 2 < 2 * P := by linarith
    have hinv : 1 / (2 * P) < 1 / 2 :=
      one_div_lt_one_div_of_lt (by norm_num) this
    linarith
  have henv : IntervalIntegrable
      (fun s => p.a * fullHeatShortConstant ^ (1 / P) *
        (C + 1) ^ (1 / P) * (r - s) ^ (-(1 / (2 * P))))
      volume 0 r := by
    have h0 : IntervalIntegrable
        (fun z : ℝ => z ^ (-(1 / (2 * P)))) volume 0 r :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    simpa using (((h0.comp_sub_left r).symm).const_mul
      (p.a * fullHeatShortConstant ^ (1 / P) * (C + 1) ^ (1 / P)))
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ r := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
  have hae : (fun s => intervalFullSemigroupOperator (r
    - s) (ell s) x) ≤ᵐ[volume.restrict (Icc (0 : ℝ) r)]
      (fun s => p.a * fullHeatShortConstant ^ (1 / P) *
        (C + 1) ^ (1 / P) * (r - s) ^ (-(1 / (2 * P)))) := by
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [hne] with s hsr hs
    have hrs : 0 < r - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hsr)
    have hrs1 : r - s ≤ 1 := by linarith [hs.1, hrh, hh1]
    have hs_h : s ∈ Icc (0 : ℝ) h := ⟨hs.1, hs.2.trans hrh⟩
    have hell_le : ∀ y, ell s y ≤ p.a * w s y := by
      intro y
      have hu := restartField_u_pos hsol ha hh hahT s y
      have hdamp : 0 ≤ p.b * (w s y) ^ p.α := by
        dsimp [w]
        exact mul_nonneg p.hb (Real.rpow_nonneg hu.le _)
      dsimp [ell, restartLogisticM, w]
      nlinarith [p.ha]
    have hmono := Chemotaxis.IntervalSemigroupConeAtoms.intervalFullSemigroupOperator_mono_of_le
      hrs (hellcont.uncurry_left s).measurable.aestronglyMeasurable
      ((hwcont.uncurry_left s).const_mul p.a).measurable.aestronglyMeasurable
      (by simpa [ell] using hellbound s)
      (fun y => by
        rw [abs_mul, abs_of_nonneg p.ha]
        exact mul_le_mul_of_nonneg_left (hwbound s y) p.ha)
      hell_le x
    let R : ℝ := P / (P - 1)
    have hRP : R.HolderConjugate P :=
      (Real.HolderConjugate.conjExponent hP).symm
    have hwint : Integrable (w s) (intervalMeasure 1) :=
      intervalMeasure_integrable_of_abs_bound
        (hwcont.uncurry_left s).measurable.aestronglyMeasurable (hwbound s)
    have hwmem : MemLp (w s) (ENNReal.ofReal P) (intervalMeasure 1) := by
      apply MemLp.of_bound (hwcont.uncurry_left s).aestronglyMeasurable Mw
      exact Filter.Eventually.of_forall fun y => by
        simpa [Real.norm_eq_abs] using hwbound s y
    have hheat := intervalFullSemigroupOperator_abs_le_Lp_short
      hrs hrs1 hRP hwmem x
    have hroot := restartField_lp_root_le_of_lp hsol ha hh hahT hP hpower hs_h
    have hheat' : intervalFullSemigroupOperator (r - s) (w s) x ≤
        (fullHeatShortConstant * (r - s) ^ (-(1 / 2 : ℝ))) ^ (1 / P) *
          (C + 1) ^ (1 / P) := by
      exact (le_abs_self _).trans (hheat.trans
        (mul_le_mul_of_nonneg_left hroot
          (Real.rpow_nonneg
            (mul_nonneg fullHeatShortConstant_nonneg
              (Real.rpow_nonneg hrs.le _)) _)))
    have hfactor :
        (fullHeatShortConstant * (r - s) ^ (-(1 / 2 : ℝ))) ^ (1 / P) =
          fullHeatShortConstant ^ (1 / P) *
            (r - s) ^ (-(1 / (2 * P))) := by
      rw [Real.mul_rpow fullHeatShortConstant_nonneg
        (Real.rpow_nonneg hrs.le _), ← Real.rpow_mul hrs.le]
      congr 1
      field_simp [ne_of_gt (lt_trans zero_lt_one hP)]
    calc
      intervalFullSemigroupOperator (r - s) (ell s) x ≤
          intervalFullSemigroupOperator (r - s) (fun y => p.a * w s y) x := hmono
      _ = p.a * intervalFullSemigroupOperator (r - s) (w s) x := by
        exact Chemotaxis.IntervalSemigroupConeAtoms.intervalFullSemigroupOperator_const_mul
          (r - s) p.a (w s) x
      _ ≤ p.a * ((fullHeatShortConstant * (r - s) ^ (-(1 / 2 : ℝ))) ^ (1 / P) *
          (C + 1) ^ (1 / P)) := mul_le_mul_of_nonneg_left hheat' p.ha
      _ = p.a * fullHeatShortConstant ^ (1 / P) *
          (C + 1) ^ (1 / P) * (r - s) ^ (-(1 / (2 * P))) := by
        rw [hfactor]
        ring
  unfold restartLogisticDuhamelM
  calc
    (∫ s in (0 : ℝ)..r, intervalFullSemigroupOperator (r - s) (ell s) x) ≤
        ∫ s in (0 : ℝ)..r,
          p.a * fullHeatShortConstant ^ (1 / P) *
            (C + 1) ^ (1 / P) * (r - s) ^ (-(1 / (2 * P))) :=
      intervalIntegral.integral_mono_ae_restrict hr.le hellint henv hae
    _ = p.a * fullHeatShortConstant ^ (1 / P) * (C + 1) ^ (1 / P) *
        (r ^ (1 - 1 / (2 * P)) / (1 - 1 / (2 * P))) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left
          (fun z : ℝ => z ^ (-(1 / (2 * P)))) r]
      simp only [sub_self, sub_zero]
      rw [integral_rpow (Or.inl (by linarith)),
        show -(1 / (2 * P)) + 1 = 1 - 1 / (2 * P) by ring,
        Real.zero_rpow (by linarith), sub_zero]
