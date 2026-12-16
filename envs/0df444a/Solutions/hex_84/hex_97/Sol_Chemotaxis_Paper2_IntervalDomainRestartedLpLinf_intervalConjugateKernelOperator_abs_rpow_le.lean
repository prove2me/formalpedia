-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainRestartedLpLinf.intervalConjugateKernelOperator_abs_rpow_le
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:29:43.717536+00:00
-- url     : https://prove2.me/submissions/13ee89c9-519a-44ee-b340-590ac6e04a20

import Definitions.hex_6a.hex_93.Def_Chemotaxis_Paper2_IntervalConjugateDuhamelMap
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

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter
open scoped Topology Interval ENNReal
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.Paper2
open Chemotaxis.HeatKernelGradientEstimates

theorem solution
    {t r p : ℝ} (ht : 0 < t) (hrp : r.HolderConjugate p)
    {f : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (intervalMeasure 1)) (x : ℝ) :
    |intervalConjugateKernelOperator t f x| ^ p ≤
      (heatGradientLinftyLinftyConstant * t ^ (-(1 / 2 : ℝ))) ^ (p / r) *
        ∫ y,
          |deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y| *
            ‖f y‖ ^ p ∂ intervalMeasure 1 := by
  let mu := intervalMeasure 1
  let K : ℝ → ℝ := fun y =>
    |deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y|
  let a : ℝ → ℝ := fun y => K y ^ (1 / r)
  let b : ℝ → ℝ := fun y => K y ^ (1 / p) * ‖f y‖
  let B : ℝ := ∫ y, K y * ‖f y‖ ^ p ∂mu
  let A : ℝ := heatGradientLinftyLinftyConstant * t ^ (-(1 / 2 : ℝ))
  have hA : 0 ≤ A := mul_nonneg heatGradientLinftyLinftyConstant_nonneg
    (Real.rpow_nonneg ht.le _)
  have hApos : 0 < A := by
    dsimp [A, heatGradientLinftyLinftyConstant]
    positivity
  have hKnonneg : ∀ y, 0 ≤ K y := fun y => abs_nonneg _
  have hKcont : ContinuousOn K (Icc (0 : ℝ) 1) := by
    dsimp [K]
    exact (continuousOn_deriv_intervalNeumannFullKernel_snd ht x).abs
  obtain ⟨MK, hMK⟩ := isCompact_Icc.exists_bound_of_continuousOn hKcont
  have hMK0 : 0 ≤ MK :=
    (norm_nonneg (K 0)).trans (hMK 0 (by norm_num))
  have ha_meas : AEStronglyMeasurable a mu := by
    apply ((hKcont.rpow_const (fun _ _ => Or.inr hrp.one_div_nonneg)).aestronglyMeasurable
      measurableSet_Icc)
  have hb_meas : AEStronglyMeasurable b mu := by
    have hkp : AEStronglyMeasurable (fun y => K y ^ (1 / p)) mu :=
      (hKcont.rpow_const (fun _ _ => Or.inr hrp.symm.one_div_nonneg)).aestronglyMeasurable
        measurableSet_Icc
    exact hkp.mul hf.aestronglyMeasurable.norm
  have ha_mem : MemLp a (ENNReal.ofReal r) mu := by
    apply MemLp.of_bound ha_meas (MK ^ (1 / r))
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    exact Filter.Eventually.of_forall fun y hy => by
      dsimp [a]
      rw [abs_of_nonneg (Real.rpow_nonneg (hKnonneg y) _)]
      exact Real.rpow_le_rpow (hKnonneg y)
        (by simpa [Real.norm_eq_abs, abs_of_nonneg (hKnonneg y)] using hMK y hy)
        hrp.one_div_nonneg
  have hb_mem : MemLp b (ENNReal.ofReal p) mu := by
    apply MemLp.of_le_mul (g := f) (c := MK ^ (1 / p)) hf hb_meas
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    exact Filter.Eventually.of_forall fun y hy => by
      dsimp [b]
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hKnonneg y) _), abs_abs]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hKnonneg y)
          (by simpa [Real.norm_eq_abs, abs_of_nonneg (hKnonneg y)] using hMK y hy)
          hrp.symm.one_div_nonneg)
        (abs_nonneg _)
  have ha_nonneg : 0 ≤ᵐ[mu] a :=
    Filter.Eventually.of_forall fun y => Real.rpow_nonneg (hKnonneg y) _
  have hb_nonneg : 0 ≤ᵐ[mu] b :=
    Filter.Eventually.of_forall fun y =>
      mul_nonneg (Real.rpow_nonneg (hKnonneg y) _) (norm_nonneg _)
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := mu) (p := r) (q := p) hrp
    ha_nonneg hb_nonneg ha_mem hb_mem
  have hsum : 1 / r + 1 / p = 1 := by
    simpa [one_div] using hrp.inv_add_inv_eq_one
  have hab : (∫ y, a y * b y ∂mu) = ∫ y, K y * ‖f y‖ ∂mu := by
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      dsimp [a, b]
      calc
        K y ^ (1 / r) * (K y ^ (1 / p) * ‖f y‖) =
            (K y ^ (1 / r) * K y ^ (1 / p)) * ‖f y‖ := by ring
        _ = K y ^ (1 / r + 1 / p) * ‖f y‖ := by
          rw [Real.rpow_add_of_nonneg (hKnonneg y)
            hrp.one_div_nonneg hrp.symm.one_div_nonneg]
        _ = K y * ‖f y‖ := by rw [hsum, Real.rpow_one]
  have hapow : (∫ y, a y ^ r ∂mu) = ∫ y, K y ∂mu := by
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      dsimp [a]
      rw [one_div, Real.rpow_inv_rpow (hKnonneg y) hrp.ne_zero]
  have hbpow : (∫ y, b y ^ p ∂mu) = B := by
    dsimp [B]
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      dsimp [b]
      rw [Real.mul_rpow (Real.rpow_nonneg (hKnonneg y) _) (abs_nonneg (f y)),
        one_div, Real.rpow_inv_rpow (hKnonneg y) hrp.symm.ne_zero]
  rw [hab, hapow, hbpow] at hholder
  have hmass : (∫ y, K y ∂mu) ≤ A := by
    dsimp [K, mu, A]
    have hcv :
        (∫ y,
          |deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y|
            ∂ intervalMeasure 1) =
          ∫ y in (0 : ℝ)..1,
            |deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y| := by
      simp only [intervalMeasure, intervalSet]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [hcv]
    exact intervalNeumannFullKernel_deriv_snd_abs_interval_integral_le ht x
  have hmass0 : 0 ≤ ∫ y, K y ∂mu := integral_nonneg fun y => hKnonneg y
  have hmassroot : (∫ y, K y ∂mu) ^ (1 / r) ≤ A ^ (1 / r) :=
    Real.rpow_le_rpow hmass0 hmass hrp.one_div_nonneg
  have hB0 : 0 ≤ B := integral_nonneg fun y =>
    mul_nonneg (hKnonneg y) (Real.rpow_nonneg (norm_nonneg _) p)
  have hkernel : ∫ y, K y * ‖f y‖ ∂mu ≤
      A ^ (1 / r) * B ^ (1 / p) := by
    exact hholder.trans (mul_le_mul_of_nonneg_right hmassroot
      (Real.rpow_nonneg hB0 _))
  have hkernel0 : 0 ≤ ∫ y, K y * ‖f y‖ ∂mu :=
    integral_nonneg fun y => mul_nonneg (hKnonneg y) (norm_nonneg _)
  have hoperator : |intervalConjugateKernelOperator t f x| ≤
      ∫ y, K y * ‖f y‖ ∂mu := by
    unfold intervalConjugateKernelOperator
    rw [abs_neg]
    calc
      |∫ y, deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y * f y ∂mu| ≤
          ∫ y, ‖deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y * f y‖ ∂mu := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
      _ = ∫ y, K y * ‖f y‖ ∂mu := by
        congr 1
        ext y
        rw [norm_mul, Real.norm_eq_abs]
  have hraised := Real.rpow_le_rpow (abs_nonneg _) (hoperator.trans hkernel)
    hrp.symm.nonneg
  calc
    |intervalConjugateKernelOperator t f x| ^ p ≤
        (A ^ (1 / r) * B ^ (1 / p)) ^ p := hraised
    _ = A ^ (p / r) * B := by
      rw [Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB0 _),
        ← Real.rpow_mul hA, ← Real.rpow_mul hB0]
      have hBexp : (1 / p) * p = 1 := by
        field_simp [hrp.symm.ne_zero]
      have hAexp : (1 / r) * p = p / r := by
        field_simp [hrp.ne_zero]
      rw [hBexp, hAexp, Real.rpow_one]
    _ = (heatGradientLinftyLinftyConstant * t ^ (-(1 / 2 : ℝ))) ^ (p / r) *
        ∫ y,
          |deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y| *
            ‖f y‖ ^ p ∂ intervalMeasure 1 := rfl
