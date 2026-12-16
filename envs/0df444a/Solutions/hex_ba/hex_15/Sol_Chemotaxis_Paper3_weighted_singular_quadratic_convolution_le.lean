-- Prove2me | solution 1 for Chemotaxis.Paper3.weighted_singular_quadratic_convolution_le
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:54:17.924165+00:00
-- url     : https://prove2.me/submissions/5ba07889-91d4-4e9a-b6d5-3a44c16e43ce

import Definitions.hex_90.hex_96.Def_Chemotaxis_Paper3_IntervalDomainDuhamelConvolution
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
noncomputable section
theorem reservedSingularKernel_integrableOn_Ioi
    {theta d : ℝ} (_htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hd : 0 < d) :
    IntegrableOn (reservedSingularKernel theta d) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (s := -theta) (b := d)
    (by linarith) (by norm_num) hd
  change IntegrableOn
    (fun x : ℝ => x ^ (-theta) * Real.exp (-d * x)) (Set.Ioi 0)
  simpa only [Real.rpow_one, neg_mul] using h
theorem reservedSingularKernel_integral_Ioi
    {theta d : ℝ} (_htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hd : 0 < d) :
    (∫ r in Set.Ioi (0 : ℝ), reservedSingularKernel theta d r) =
      reservedSingularKernelMass theta d := by
  have h := integral_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (q := -theta) (b := d)
    (by norm_num) (by linarith) hd
  change (∫ x in Set.Ioi (0 : ℝ),
      x ^ (-theta) * Real.exp (-d * x)) =
    d ^ (theta - 1) * Real.Gamma (1 - theta)
  have he1 : -1 + theta = theta - 1 := by ring
  have he2 : -theta + 1 = 1 - theta := by ring
  norm_num [Real.rpow_one] at h
  simpa only [neg_mul, he1, he2, show -(1 - theta) = theta - 1 by ring]
    using h
end
end Chemotaxis.Paper3
end

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Real

theorem solution
    {theta omega rate t : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hrate : 0 < rate) (hromega : rate < omega) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t,
        (t - s) ^ (-theta) * Real.exp (-omega * (t - s)) *
          Real.exp (-2 * rate * s)) ≤
      Real.exp (-rate * t) *
        reservedSingularKernelMass theta (omega - rate) := by
  let d : ℝ := omega - rate
  let base : ℝ → ℝ := reservedSingularKernel theta d
  let major : ℝ → ℝ := fun s => Real.exp (-rate * t) * base (t - s)
  let source : ℝ → ℝ := fun s =>
    (t - s) ^ (-theta) * Real.exp (-omega * (t - s)) *
      Real.exp (-2 * rate * s)
  have hd : 0 < d := sub_pos.mpr hromega
  have hbaseIoi : IntegrableOn base (Set.Ioi 0) := by
    simpa [base] using
      reservedSingularKernel_integrableOn_Ioi htheta0 htheta1 hd
  have hbaseIci : IntegrableOn base (Set.Ici 0) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hbaseIoi
  have huIcc : Set.uIcc (0 : ℝ) t ⊆ Set.Ici 0 := by
    rw [Set.uIcc_of_le ht]
    exact fun r hr => hr.1
  have hbaseInt : IntervalIntegrable base volume (0 : ℝ) t :=
    (hbaseIci.mono_set huIcc).intervalIntegrable
  have hcompInt : IntervalIntegrable (fun s => base (t - s)) volume (0 : ℝ) t := by
    simpa using (hbaseInt.comp_sub_left t).symm
  have hmajorInt : IntervalIntegrable major volume (0 : ℝ) t :=
    hcompInt.const_mul (Real.exp (-rate * t))
  have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) t, source s ≤ major s := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hr0 : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have hpow0 : 0 ≤ (t - s) ^ (-theta) := Real.rpow_nonneg hr0 _
    have hexps : Real.exp (-rate * s) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hexpEq :
        Real.exp (-omega * (t - s)) * Real.exp (-2 * rate * s) =
          Real.exp (-rate * t) * Real.exp (-d * (t - s)) *
            Real.exp (-rate * s) := by
      calc
        Real.exp (-omega * (t - s)) * Real.exp (-2 * rate * s) =
            Real.exp ((-omega * (t - s)) + (-2 * rate * s)) := by
          rw [Real.exp_add]
        _ = Real.exp ((-rate * t) + (-d * (t - s)) + (-rate * s)) := by
          congr 1
          dsimp [d]
          ring
        _ = Real.exp (-rate * t) * Real.exp (-d * (t - s)) *
            Real.exp (-rate * s) := by
          rw [Real.exp_add, Real.exp_add]
    dsimp only [source, major, base, reservedSingularKernel]
    rw [show
      (t - s) ^ (-theta) * Real.exp (-omega * (t - s)) *
          Real.exp (-2 * rate * s) =
        (t - s) ^ (-theta) *
          (Real.exp (-omega * (t - s)) * Real.exp (-2 * rate * s)) by ring]
    rw [hexpEq]
    calc
      (t - s) ^ (-theta) *
          (Real.exp (-rate * t) * Real.exp (-d * (t - s)) *
            Real.exp (-rate * s)) ≤
        (t - s) ^ (-theta) *
          (Real.exp (-rate * t) * Real.exp (-d * (t - s)) * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexps
            (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))) hpow0
      _ = Real.exp (-rate * t) *
          ((t - s) ^ (-theta) * Real.exp (-d * (t - s))) := by ring
  have hsource_meas : AEStronglyMeasurable source
      (volume.restrict (Set.uIoc (0 : ℝ) t)) := by
    apply Measurable.aestronglyMeasurable
    dsimp [source]
    fun_prop
  have hsourceInt : IntervalIntegrable source volume (0 : ℝ) t := by
    apply hmajorInt.mono_fun
    · exact hsource_meas
    · refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
      refine Filter.Eventually.of_forall (fun s hs => ?_)
      have hsIcc : s ∈ Set.Icc (0 : ℝ) t := by
        rw [Set.uIoc_of_le ht] at hs
        exact ⟨le_of_lt hs.1, hs.2⟩
      have hsource0 : 0 ≤ source s := by
        dsimp [source]
        exact mul_nonneg
          (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hsIcc.2) _)
            (Real.exp_nonneg _)) (Real.exp_nonneg _)
      have hmajor0 : 0 ≤ major s := by
        dsimp [major, base, reservedSingularKernel]
        exact mul_nonneg (Real.exp_nonneg _)
          (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hsIcc.2) _)
            (Real.exp_nonneg _))
      simpa [Real.norm_eq_abs, abs_of_nonneg hsource0,
        abs_of_nonneg hmajor0] using hpoint s hsIcc
  have hmono :
      (∫ s in (0 : ℝ)..t, source s) ≤
        ∫ s in (0 : ℝ)..t, major s :=
    intervalIntegral.integral_mono_on ht hsourceInt hmajorInt hpoint
  have hmajorEq :
      (∫ s in (0 : ℝ)..t, major s) =
        Real.exp (-rate * t) * ∫ r in (0 : ℝ)..t, base r := by
    dsimp [major]
    rw [intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_comp_sub_left, sub_self, tsub_zero]
  have hbase_nonneg : ∀ᵐ r ∂volume.restrict (Set.Ioi 0), 0 ≤ base r := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
    refine Filter.Eventually.of_forall (fun r hr => ?_)
    dsimp [base, reservedSingularKernel]
    exact mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_nonneg _)
  have hbaseInterval_le :
      (∫ r in (0 : ℝ)..t, base r) ≤
        ∫ r in Set.Ioi (0 : ℝ), base r := by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_mono_set hbaseIoi hbase_nonneg
      (Filter.Eventually.of_forall (fun r hr => Set.Ioc_subset_Ioi_self hr))
  calc
    (∫ s in (0 : ℝ)..t,
        (t - s) ^ (-theta) * Real.exp (-omega * (t - s)) *
          Real.exp (-2 * rate * s)) =
        ∫ s in (0 : ℝ)..t, source s := rfl
    _ ≤ ∫ s in (0 : ℝ)..t, major s := hmono
    _ = Real.exp (-rate * t) * ∫ r in (0 : ℝ)..t, base r := hmajorEq
    _ ≤ Real.exp (-rate * t) * ∫ r in Set.Ioi (0 : ℝ), base r :=
      mul_le_mul_of_nonneg_left hbaseInterval_le (Real.exp_nonneg _)
    _ = Real.exp (-rate * t) *
        reservedSingularKernelMass theta (omega - rate) := by
      rw [show (∫ r in Set.Ioi (0 : ℝ), base r) =
          reservedSingularKernelMass theta d by
        simpa [base] using
          reservedSingularKernel_integral_Ioi htheta0 htheta1 hd]
