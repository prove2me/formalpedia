-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit.positiveFloorPicardDataM_exists_uniform
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:33:35.438+00:00
-- url     : https://prove2.me/submissions/ed738fbf-9d45-42af-bfe8-5b1592961d06

import Definitions.hex_b4.hex_dc.Def_Chemotaxis_Paper2_IntervalConjugateKernelJointMeas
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
import Theorems.hex_0d.hex_d4.Thm_Chemotaxis_IntervalDomainMConjugateConePreserved_intervalConjugateDuhamelMapM_hasContinuousSlices_of_ball
import Theorems.hex_67.hex_76.Thm_Chemotaxis_Paper2_IntervalDomainMConjugateMapBounds_intervalConjugateDuhamelMapM_diff_bound_of_positive_cone

set_option maxSynthPendingDepth 3

section
open MeasureTheory
open scoped Topology
namespace Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalDomain
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Full Neumann semigroup lower bound.**  If `c ≤ f(y)` for all `y ∈ [0,1]`
and `|f(y)| ≤ B`, then `c ≤ S(t)f(x)`.

Proof: `c = c·∫K = ∫(K·c) ≤ ∫(K·f) = S(t)f(x)`, the inequality using `K ≥ 0`
and `c ≤ f` on the support `[0,1]` of `intervalMeasure 1`. -/
theorem intervalFullSemigroupOperator_lower_bound {t : ℝ} (ht : 0 < t)
    {f : ℝ → ℝ} {c B : ℝ} (hc : 0 ≤ c) (hcB : c ≤ B)
    (hf_meas : AEStronglyMeasurable f (intervalMeasure 1))
    (hf_lower : ∀ y, y ∈ Set.Icc (0 : ℝ) 1 → c ≤ f y)
    (hf_bound : ∀ y, |f y| ≤ B) (x : ℝ) :
    c ≤ intervalFullSemigroupOperator t f x := by
  have _ := hcB
  unfold intervalFullSemigroupOperator
  have hK_nn := fun y => intervalNeumannFullKernel_nonneg ht x y
  have hK_int := intervalNeumannFullKernel_integrable ht x
  have hmass := intervalNeumannFullKernel_intervalMeasure_integral_eq_one ht x
  -- K·f is integrable (bounded by B·K, same proof as in Linfty_bound)
  have hKf_int : Integrable (fun y => intervalNeumannFullKernel t x y * f y)
      (intervalMeasure 1) := by
    apply Integrable.mono (hK_int.mul_const B)
    · exact ((continuousOn_intervalNeumannFullKernel_snd ht x).aestronglyMeasurable
        measurableSet_Icc).mul hf_meas
    · apply Filter.Eventually.of_forall
      intro y
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn y)]
      exact mul_le_mul_of_nonneg_left (le_trans (hf_bound y) (le_abs_self B)) (hK_nn y)
  calc c = c * 1 := (mul_one c).symm
    _ = c * ∫ y, intervalNeumannFullKernel t x y ∂(intervalMeasure 1) := by rw [hmass]
    _ = ∫ y, c * intervalNeumannFullKernel t x y ∂(intervalMeasure 1) :=
        (integral_const_mul c _).symm
    _ = ∫ y, intervalNeumannFullKernel t x y * c ∂(intervalMeasure 1) := by
        congr 1; ext y; ring
    _ ≤ ∫ y, intervalNeumannFullKernel t x y * f y ∂(intervalMeasure 1) := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall (fun y => mul_nonneg (hK_nn y) hc)
        · exact hKf_int
        · change ∀ᵐ y ∂(intervalMeasure 1), _
          unfold intervalMeasure intervalSet
          rw [ae_restrict_iff' measurableSet_Icc]
          exact Filter.Eventually.of_forall fun y hy =>
            mul_le_mul_of_nonneg_left (hf_lower y hy) (hK_nn y)
end Chemotaxis.IntervalNeumannFullKernel
end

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
open Chemotaxis.IntervalConjugateChemFluxIntegrable (conjugateChemFlux_duhamel_intervalIntegrable_of_ball)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem chemFluxMSupConstant_nonneg
    (p : CM2Params) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ chemFluxMSupConstant p M := by
  unfold chemFluxMSupConstant
  exact mul_nonneg (Real.rpow_nonneg hM _)
    (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg hM _))))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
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

section
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalDomainMConjugateConePreserved
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator intervalConjugateKernelOperator_abs_le)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (intervalConjugateDuhamelMapM chemFluxMLifted)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant)
open Chemotaxis.IntervalConjugateKernelJointMeas (intervalConjugateKernelOperator_continuous_of_bounded
  intervalConjugateKernelOperator_s_param_joint_measurable)
open Chemotaxis.IntervalMildPicardThreshold (intervalFullSemigroupOperator_joint_measurable_prime
  variable_interval_integral_measurable_prime
  intervalFullSemigroupOperator_s_param_joint_measurable_prime)
variable {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Joint-measurability preservation** for the conjugate map. -/
theorem intervalConjugateDuhamelMapM_hasJointMeasurability_of_ball
    (hLift_meas : Measurable (intervalDomainLift u₀))
    {w : ℝ → intervalDomainPoint → ℝ}
    (hQ_meas : Measurable (Function.uncurry (fun s y => chemFluxMLifted p (w s) y)))
    (hL_meas : Measurable (Function.uncurry (fun s y => logisticLifted p (w s) y))) :
    HasJointMeasurability (fun t x => intervalConjugateDuhamelMapM p u₀ w t x) := by
  have hSg_meas : Measurable (fun q : ℝ × ℝ =>
      intervalFullSemigroupOperator q.1 (intervalDomainLift u₀) q.2) :=
    intervalFullSemigroupOperator_joint_measurable_prime hLift_meas
  have hB_integrand : Measurable (fun r : (ℝ × ℝ) × ℝ =>
      intervalConjugateKernelOperator (r.1.1 - r.2) (chemFluxMLifted p (w r.2)) r.1.2) :=
    intervalConjugateKernelOperator_s_param_joint_measurable hQ_meas
  have hB : Measurable (fun q : ℝ × ℝ =>
      ∫ s in (0 : ℝ)..q.1,
        intervalConjugateKernelOperator (q.1 - s) (chemFluxMLifted p (w s)) q.2) :=
    variable_interval_integral_measurable_prime hB_integrand
  have hVal_integrand : Measurable (fun r : (ℝ × ℝ) × ℝ =>
      intervalFullSemigroupOperator (r.1.1 - r.2) (logisticLifted p (w r.2)) r.1.2) :=
    intervalFullSemigroupOperator_s_param_joint_measurable_prime hL_meas
  have hVal : Measurable (fun q : ℝ × ℝ =>
      ∫ s in (0 : ℝ)..q.1,
        intervalFullSemigroupOperator (q.1 - s) (logisticLifted p (w s)) q.2) :=
    variable_interval_integral_measurable_prime hVal_integrand
  have hinside : Measurable (fun q : ℝ × ℝ =>
      intervalFullSemigroupOperator q.1 (intervalDomainLift u₀) q.2
        + (-p.χ₀) * (∫ s in (0 : ℝ)..q.1,
          intervalConjugateKernelOperator (q.1 - s) (chemFluxMLifted p (w s)) q.2)
        + ∫ s in (0 : ℝ)..q.1,
          intervalFullSemigroupOperator (q.1 - s) (logisticLifted p (w s)) q.2) :=
    (hSg_meas.add (measurable_const.mul hB)).add hVal
  have hfield :
      (fun q : ℝ × ℝ =>
        intervalDomainLift
          (fun x : intervalDomainPoint => intervalConjugateDuhamelMapM p u₀ w q.1 x) q.2) =
        fun q : ℝ × ℝ =>
          if q.2 ∈ Set.Icc (0 : ℝ) 1 then
            intervalFullSemigroupOperator q.1 (intervalDomainLift u₀) q.2
              + (-p.χ₀) * (∫ s in (0 : ℝ)..q.1,
                intervalConjugateKernelOperator (q.1 - s) (chemFluxMLifted p (w s)) q.2)
              + ∫ s in (0 : ℝ)..q.1,
                intervalFullSemigroupOperator (q.1 - s) (logisticLifted p (w s)) q.2
          else 0 := by
    funext q
    by_cases hy : q.2 ∈ Set.Icc (0 : ℝ) 1
    · simp [intervalDomainLift, intervalConjugateDuhamelMapM, hy]
    · simp [intervalDomainLift, hy]
  change Measurable (fun q : ℝ × ℝ =>
    intervalDomainLift
      (fun x : intervalDomainPoint => intervalConjugateDuhamelMapM p u₀ w q.1 x) q.2)
  rw [hfield]
  exact Measurable.ite (measurableSet_Icc.preimage measurable_snd) hinside measurable_const
end Chemotaxis.IntervalDomainMConjugateConePreserved
end
end

open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.PDE.PositiveFloorPicard
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalFullSemigroupOperator_Linfty_bound
  intervalFullSemigroupOperator_lower_bound)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted intervalConjugateDuhamelMapM IntervalConjugateMildSolutionM
  chemFluxMLifted_abs_le_of_pos_slice chemFluxMLifted_uncurry_measurable
  chemFluxMLifted_integrable_of_pos_slice)
open Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.IntervalDomainMConjugateConePreserved
open Chemotaxis.IntervalConjugateBallSupBound (valueDuhamel_sup_bound_of_ball)
open Chemotaxis.IntervalMildPicardThreshold (intervalFullSemigroupOperator_joint_measurable_prime
  intervalDomainLift_measurable_of_continuous_prime logisticLifted_joint_measurable_prime)
open Chemotaxis.IntervalDuhamelIntegrability (intervalFullSemigroupOperator_continuous_of_bounded)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1

theorem solution
    (p : CM2Params) (Braw floor : ℝ) (hfloor_pos : 0 < floor) :
    ∃ T : ℝ, 0 < T ∧
      ∀ u₀ : intervalDomainPoint → ℝ,
        Continuous u₀ →
        (∀ x, |u₀ x| ≤ Braw) →
        (∀ x, floor ≤ u₀ x) →
        ∃ D : PositiveFloorPicardData (conjugateMBase u₀) (conjugateMPhi p u₀),
          D.T = T := by
  classical
  set c : ℝ := floor / 2 with hc
  have hc_pos : 0 < c := by rw [hc]; linarith
  set B0 : ℝ := max (max Braw floor) 1 with hB0
  have hB0_ge_one : (1 : ℝ) ≤ B0 := le_max_right _ _
  have hB0_pos : 0 < B0 := one_pos.trans_le hB0_ge_one
  have hfloor_le_B0 : floor ≤ B0 :=
    (le_max_right Braw floor).trans (le_max_left _ _)
  set M : ℝ := 2 * B0 with hM
  have hM_pos : 0 < M := by rw [hM]; linarith
  have hM_nn : 0 ≤ M := hM_pos.le
  have hB0_le_M : B0 ≤ M := by rw [hM]; linarith
  have hcM : c ≤ M := by rw [hc, hM]; linarith [hfloor_le_B0]
  obtain ⟨CL, hCL_pos, hCL_lip⟩ :=
    Chemotaxis.IntervalDomainExistence.intervalLogisticSource_lipschitz p hM_pos
  have hCL_nn : 0 ≤ CL := hCL_pos.le
  set CQsup : ℝ := chemFluxMSupConstant p M with hCQsup
  have hCQsup_nn : 0 ≤ CQsup := chemFluxMSupConstant_nonneg p hM_nn
  set CQlip : ℝ := chemFluxMLipschitzConstant p c M with hCQlip
  have hCQlip_nn : 0 ≤ CQlip :=
    chemFluxMLipschitzConstant_nonneg p hc_pos hcM
  set CLsup : ℝ := M * (p.a + p.b * M ^ p.α) with hCLsup
  have hCLsup_nn : 0 ≤ CLsup :=
    mul_nonneg hM_nn
      (add_nonneg p.ha (mul_nonneg p.hb (Real.rpow_nonneg hM_nn _)))
  set Cg : ℝ := heatGradientLinftyLinftyConstant with hCg
  have hCg_nn : 0 ≤ Cg := heatGradientLinftyLinftyConstant_nonneg
  set CQmax : ℝ := max CQlip CQsup with hCQmax
  have hCQmax_nn : 0 ≤ CQmax := le_max_of_le_left hCQlip_nn
  set CLmax : ℝ := max CL CLsup with hCLmax
  have hCLmax_nn : 0 ≤ CLmax := le_max_of_le_left hCL_nn
  set A : ℝ := |p.χ₀| * (Cg * 2 * CQmax) + 1 with hA
  set Bc : ℝ := CLmax + 1 with hBc
  have hA_nn : 0 ≤ A := by
    rw [hA]
    have := mul_nonneg (abs_nonneg p.χ₀)
      (mul_nonneg (mul_nonneg hCg_nn (by norm_num : (0 : ℝ) ≤ 2)) hCQmax_nn)
    linarith
  have hBc_nn : 0 ≤ Bc := by rw [hBc]; linarith
  set δ : ℝ := min 1 (min c B0) with hδ
  have hδ_pos : 0 < δ := lt_min one_pos (lt_min hc_pos hB0_pos)
  obtain ⟨T, hT_pos, hAT⟩ :=
    exists_small_contraction_time_target hA_nn hBc_nn hδ_pos
  refine ⟨T, hT_pos, ?_⟩
  intro u₀ hu₀_cont hBraw hu₀_floor
  have hu₀_le_B0 : ∀ x, |u₀ x| ≤ B0 := fun x ↦
    (hBraw x).trans ((le_max_left Braw floor).trans (le_max_left _ _))
  have hu₀_nonneg : ∀ x, 0 ≤ u₀ x := fun x ↦
    hfloor_pos.le.trans (hu₀_floor x)
  have hsqrt_nn : 0 ≤ Real.sqrt T := Real.sqrt_nonneg T
  have hbudget_mono : ∀ q l : ℝ, 0 ≤ q → 0 ≤ l → q ≤ CQmax → l ≤ CLmax →
      |p.χ₀| * (Cg * (2 * Real.sqrt T) * q) + T * l ≤
        A * Real.sqrt T + Bc * T := by
    intro q l hq _hl hqle hlle
    have hstep : Cg * (2 * Real.sqrt T) * q ≤
        Cg * 2 * CQmax * Real.sqrt T := by
      have hcg2 : 0 ≤ Cg * 2 := by positivity
      nlinarith [mul_nonneg hcg2 hsqrt_nn, hqle, hq, hCg_nn]
    have h1 : |p.χ₀| * (Cg * (2 * Real.sqrt T) * q) ≤
        |p.χ₀| * (Cg * 2 * CQmax) * Real.sqrt T := by
      calc
        |p.χ₀| * (Cg * (2 * Real.sqrt T) * q) ≤
            |p.χ₀| * (Cg * 2 * CQmax * Real.sqrt T) :=
          mul_le_mul_of_nonneg_left hstep (abs_nonneg _)
        _ = _ := by ring
    have h2 : T * l ≤ T * CLmax :=
      mul_le_mul_of_nonneg_left hlle hT_pos.le
    rw [hA, hBc]
    nlinarith
  have hK_lt : |p.χ₀| * (Cg * (2 * Real.sqrt T) * CQlip) + T * CL < 1 := by
    have hb := hbudget_mono CQlip CL hCQlip_nn hCL_nn
      (le_max_left _ _) (le_max_left _ _)
    exact lt_of_le_of_lt hb (hAT.trans_le (min_le_left _ _))
  have hfloor_small :
      |p.χ₀| * (Cg * (2 * Real.sqrt T) * CQsup) + T * CLsup ≤ floor / 2 := by
    have hb := hbudget_mono CQsup CLsup hCQsup_nn hCLsup_nn
      (le_max_right _ _) (le_max_right _ _)
    have hδbound := le_of_lt (hb.trans_lt hAT)
    exact hδbound.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmapsto_budget : B0 +
      (|p.χ₀| * (Cg * (2 * Real.sqrt T) * CQsup) + T * CLsup) ≤ M := by
    have hb := hbudget_mono CQsup CLsup hCQsup_nn hCLsup_nn
      (le_max_right _ _) (le_max_right _ _)
    have hcorr : |p.χ₀| * (Cg * (2 * Real.sqrt T) * CQsup) + T * CLsup ≤ B0 :=
      (le_of_lt (hb.trans_lt hAT)).trans
        ((min_le_right _ _).trans (min_le_right _ _))
    rw [hM]
    linarith
  have hLift_bound : ∀ y, |intervalDomainLift u₀ y| ≤ B0 := by
    intro y
    unfold intervalDomainLift
    split_ifs with hy
    · exact hu₀_le_B0 ⟨y, hy⟩
    · simpa using hB0_pos.le
  have hLift_meas : Measurable (intervalDomainLift u₀) :=
    intervalDomainLift_measurable_of_continuous_prime hu₀_cont
  have hsemigroup_floor : ∀ t, 0 < t → ∀ y,
      floor ≤ intervalFullSemigroupOperator t (intervalDomainLift u₀) y := by
    intro t ht y
    exact intervalFullSemigroupOperator_lower_bound ht hfloor_pos.le hfloor_le_B0
      hLift_meas.aestronglyMeasurable
      (fun z hz ↦ by
        simpa [intervalDomainLift, hz] using hu₀_floor ⟨z, hz⟩)
      hLift_bound y
  have hflux_sup_w : ∀ (w : Trajectory),
      (∀ τ, 0 < τ → τ ≤ T → ∀ x, |w τ x| ≤ M) →
      (∀ τ, 0 < τ → τ ≤ T → ∀ x, c ≤ w τ x) →
      HasContinuousSlices T w →
      ∀ τ, 0 < τ → τ ≤ T → ∀ y,
        |chemFluxMLifted p (w τ) y| ≤ CQsup := by
    intro w hwb hwf hwc τ hτ hτT y
    simpa [hCQsup, chemFluxMSupConstant] using
      chemFluxMLifted_abs_le_of_pos_slice p hc_pos hcM
        (hwb τ hτ hτT) (hwf τ hτ hτT) (hwc τ hτ hτT) y
  have hlog_sup_w : ∀ (w : Trajectory),
      (∀ τ, 0 < τ → τ ≤ T → ∀ x, |w τ x| ≤ M) →
      ∀ τ, 0 < τ → τ ≤ T → ∀ y,
        |logisticLifted p (w τ) y| ≤ CLsup := by
    intro w hwb τ hτ hτT y
    exact Chemotaxis.IntervalDomainExistence.intervalLogisticSource_lift_abs_bound
      p hM_pos (hwb τ hτ hτT) y
  have hPhiB_le : ∀ (w : Trajectory),
      (∀ τ, 0 < τ → τ ≤ T → ∀ x, |w τ x| ≤ M) →
      (∀ τ, 0 < τ → τ ≤ T → ∀ x, c ≤ w τ x) →
      HasContinuousSlices T w →
      ∀ t, 0 < t → t ≤ T → ∀ x, |conjugateMPhi p u₀ w t x| ≤ M := by
    intro w hwb hwf hwc t ht htT x
    have hH := intervalFullSemigroupOperator_Linfty_bound
      ht hB0_pos.le hLift_bound x.1
    have hB : |(-p.χ₀) * (∫ s in (0 : ℝ)..t,
        intervalConjugateKernelOperator (t - s) (chemFluxMLifted p (w s)) x.1)| ≤
        |p.χ₀| * (Cg * (2 * Real.sqrt T) * CQsup) := by
      rw [abs_mul, abs_neg]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [hCg]
      exact conjugateMDuhamel_sup_bound_of_positive_cone_univ
        p hc_pos hcM hCQsup_nn hwb hwf hwc
        (hflux_sup_w w hwb hwf hwc) ht htT x
    have hL := valueDuhamel_sup_bound_of_ball p hM_pos hCLsup_nn hwb
      (hlog_sup_w w hwb) ht htT x
    change |intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1 +
      (-p.χ₀) * (∫ s in (0 : ℝ)..t,
        intervalConjugateKernelOperator (t - s) (chemFluxMLifted p (w s)) x.1) +
      ∫ s in (0 : ℝ)..t,
        intervalFullSemigroupOperator (t - s) (logisticLifted p (w s)) x.1| ≤ M
    calc
      _ ≤ (|intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1| +
          |(-p.χ₀) * (∫ s in (0 : ℝ)..t,
            intervalConjugateKernelOperator (t - s) (chemFluxMLifted p (w s)) x.1)|) +
          |∫ s in (0 : ℝ)..t,
            intervalFullSemigroupOperator (t - s) (logisticLifted p (w s)) x.1| := by
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ B0 + (|p.χ₀| * (Cg * (2 * Real.sqrt T) * CQsup) + T * CLsup) := by
        linarith
      _ ≤ M := hmapsto_budget
  have hPhi_floor : ∀ (w : Trajectory),
      (∀ τ, 0 < τ → τ ≤ T → ∀ x, |w τ x| ≤ M) →
      (∀ τ, 0 < τ → τ ≤ T → ∀ x, c ≤ w τ x) →
      HasContinuousSlices T w →
      ∀ t, 0 < t → t ≤ T → ∀ x, c ≤ conjugateMPhi p u₀ w t x := by
    intro w hwb hwf hwc t ht htT x
    have hB := conjugateMDuhamel_sup_bound_of_positive_cone_univ
      p hc_pos hcM hCQsup_nn hwb hwf hwc
      (hflux_sup_w w hwb hwf hwc) ht htT x
    have hL := valueDuhamel_sup_bound_of_ball p hM_pos hCLsup_nn hwb
      (hlog_sup_w w hwb) ht htT x
    let corr := (-p.χ₀) * (∫ s in (0 : ℝ)..t,
      intervalConjugateKernelOperator (t - s) (chemFluxMLifted p (w s)) x.1) +
      ∫ s in (0 : ℝ)..t,
        intervalFullSemigroupOperator (t - s) (logisticLifted p (w s)) x.1
    have hcorr : |corr| ≤
        |p.χ₀| * (Cg * (2 * Real.sqrt T) * CQsup) + T * CLsup := by
      dsimp [corr]
      calc
        _ ≤ |(-p.χ₀) * (∫ s in (0 : ℝ)..t,
              intervalConjugateKernelOperator (t - s)
                (chemFluxMLifted p (w s)) x.1)| +
            |∫ s in (0 : ℝ)..t,
              intervalFullSemigroupOperator (t - s)
                (logisticLifted p (w s)) x.1| := abs_add_le _ _
        _ ≤ _ := add_le_add
          (by simpa [abs_mul, hCg] using
            mul_le_mul_of_nonneg_left hB (abs_nonneg p.χ₀)) hL
    have hcorr_lower :
        -( |p.χ₀| * (Cg * (2 * Real.sqrt T) * CQsup) + T * CLsup) ≤ corr :=
      neg_le_of_abs_le hcorr
    have hPhi : conjugateMPhi p u₀ w t x =
        intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1 + corr := by
      simp only [conjugateMPhi, intervalConjugateDuhamelMapM]
      dsimp [corr]
      ring
    rw [hPhi]
    rw [hc]
    linarith [hsemigroup_floor t ht x.1, hfloor_small]
  have hcont_preserved_pf : ∀ (w : Trajectory),
      (∀ t, 0 < t → t ≤ T → ∀ x, |w t x| ≤ M) →
      (∀ t, 0 < t → t ≤ T → ∀ x, c ≤ w t x) →
      HasContinuousSlices T w → HasJointMeasurability w →
      HasContinuousSlices T (conjugateMPhi p u₀ w) := by
    intro w hwb hwf hwc hwm
    have hQ_meas : Measurable
        (Function.uncurry (fun s y ↦ chemFluxMLifted p (w s) y)) := by
      simpa [Function.uncurry] using
        chemFluxMLifted_uncurry_measurable (p := p) (u := w) hwm
    have hL_meas : Measurable
        (Function.uncurry (fun s y ↦ logisticLifted p (w s) y)) := by
      exact logisticLifted_joint_measurable_prime hwm
    have hL_slice_meas : ∀ s,
        AEStronglyMeasurable (logisticLifted p (w s)) (intervalMeasure 1) :=
      fun s ↦
        (hL_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    exact intervalConjugateDuhamelMapM_hasContinuousSlices_of_ball
      hB0_pos.le hCLsup_nn hLift_bound hLift_meas hQ_meas hL_meas
      (fun s hs hsT ↦ chemFluxMLifted_integrable_of_pos_slice p hc_pos hcM
        (hwb s hs hsT) (hwf s hs hsT) (hwc s hs hsT))
      hL_slice_meas (hflux_sup_w w hwb hwf hwc) (hlog_sup_w w hwb)
  have hmeas_preserved_pf : ∀ w, HasJointMeasurability w →
      HasJointMeasurability (conjugateMPhi p u₀ w) := by
    intro w hwm
    have hQ_meas : Measurable
        (Function.uncurry (fun s y ↦ chemFluxMLifted p (w s) y)) := by
      simpa [Function.uncurry] using
        chemFluxMLifted_uncurry_measurable (p := p) (u := w) hwm
    have hL_meas : Measurable
        (Function.uncurry (fun s y ↦ logisticLifted p (w s) y)) := by
      exact logisticLifted_joint_measurable_prime hwm
    exact intervalConjugateDuhamelMapM_hasJointMeasurability_of_ball
      hLift_meas hQ_meas hL_meas
  let D : PositiveFloorPicardData (conjugateMBase u₀) (conjugateMPhi p u₀) := {
    T := T, M := M, c := c
    K := |p.χ₀| * (Cg * (2 * Real.sqrt T) * CQlip) + T * CL
    C₀ := 2 * M
    hT := hT_pos, hM := hM_pos, hc := hc_pos
    hK := hK_lt
    hK_nn := by
      exact add_nonneg
        (mul_nonneg (abs_nonneg _)
          (mul_nonneg
            (mul_nonneg hCg_nn (mul_nonneg (by norm_num) hsqrt_nn)) hCQlip_nn))
        (mul_nonneg hT_pos.le hCL_nn)
    hC₀ := by linarith
    hbase_ball := by
      intro t ht _ x
      exact (intervalFullSemigroupOperator_Linfty_bound
        ht hB0_pos.le hLift_bound x.1).trans hB0_le_M
    hbase_floor := by
      intro t ht _ x
      dsimp [conjugateMBase]
      rw [hc]
      linarith [hsemigroup_floor t ht x.1]
    hbase_cont := by
      intro t ht _
      exact (intervalFullSemigroupOperator_continuous_of_bounded ht hB0_pos.le
        hLift_bound hLift_meas.aestronglyMeasurable).comp continuous_subtype_val
    hbase_meas := by
      have hSg_meas : Measurable (fun q : ℝ × ℝ ↦
          intervalFullSemigroupOperator q.1 (intervalDomainLift u₀) q.2) :=
        intervalFullSemigroupOperator_joint_measurable_prime hLift_meas
      change Measurable (fun q : ℝ × ℝ ↦
        intervalDomainLift (conjugateMBase u₀ q.1) q.2)
      have heq : (fun q : ℝ × ℝ ↦
          intervalDomainLift (conjugateMBase u₀ q.1) q.2) =
          fun q ↦ if q.2 ∈ Set.Icc (0 : ℝ) 1 then
            intervalFullSemigroupOperator q.1 (intervalDomainLift u₀) q.2 else 0 := by
        funext q
        by_cases hy : q.2 ∈ Set.Icc (0 : ℝ) 1 <;>
          simp [conjugateMBase, intervalDomainLift, hy]
      rw [heq]
      exact Measurable.ite (measurableSet_Icc.preimage measurable_snd)
        hSg_meas measurable_const
    hmapsTo := hPhiB_le
    hmapsTo_floor := hPhi_floor
    hcont_preserved := hcont_preserved_pf
    hmeas_preserved := hmeas_preserved_pf
    hcontract := by
      intro u w d hub huf hwb hwf huc hwc hum hwm hd t ht htT x
      simpa [conjugateMPhi, hCg, hCQlip] using
        intervalConjugateDuhamelMapM_diff_bound_of_positive_cone
          p (u₀ := u₀) hT_pos hc_pos hcM hCL_nn hCL_lip
          hub huf hwb hwf huc hwc hum hwm hd ht htT x
    hbase_diff := by
      intro t ht htT x
      change |conjugateMPhi p u₀ (conjugateMBase u₀) t x -
        conjugateMBase u₀ t x| ≤ 2 * M
      have h0 := (intervalFullSemigroupOperator_Linfty_bound
        ht hB0_pos.le hLift_bound x.1).trans hB0_le_M
      have h0' : |conjugateMBase u₀ t x| ≤ M := by
        simpa [conjugateMBase] using h0
      have h1 : |conjugateMPhi p u₀ (conjugateMBase u₀) t x| ≤ M := by
        exact hPhiB_le _
          (fun τ hτ _ z ↦ (intervalFullSemigroupOperator_Linfty_bound
            hτ hB0_pos.le hLift_bound z.1).trans hB0_le_M)
          (fun τ hτ _ z ↦ by
            rw [hc]
            linarith [hsemigroup_floor τ hτ z.1])
          (fun τ hτ _ ↦
            (intervalFullSemigroupOperator_continuous_of_bounded hτ hB0_pos.le
              hLift_bound hLift_meas.aestronglyMeasurable).comp
                continuous_subtype_val)
          t ht htT x
      calc
        |conjugateMPhi p u₀ (conjugateMBase u₀) t x -
            conjugateMBase u₀ t x| ≤
            |conjugateMPhi p u₀ (conjugateMBase u₀) t x| +
              |conjugateMBase u₀ t x| := abs_sub _ _
        _ ≤ M + M := add_le_add h1 h0'
        _ = 2 * M := by ring
  }
  exact ⟨D, rfl⟩
