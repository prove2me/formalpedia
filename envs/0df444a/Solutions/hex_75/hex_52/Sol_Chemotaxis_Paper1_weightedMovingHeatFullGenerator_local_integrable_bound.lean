-- Prove2me | solution 1 for Chemotaxis.Paper1.weightedMovingHeatFullGenerator_local_integrable_bound
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:29:24.414704+00:00
-- url     : https://prove2.me/submissions/598aaf8f-a02f-4370-ae0c-99952758dc94

import Definitions.hex_8b.hex_73.Def_Chemotaxis_Paper1_WholeLineCauchyBUCHeatPositiveTime
import Definitions.hex_38.hex_45.Def_Chemotaxis_Paper1_WholeLineConvolutionDifferentiation
import Definitions.hex_41.hex_70.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityL2Semigroup
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
open scoped Nat NNReal ContDiff
noncomputable section
namespace Chemotaxis.Paper1
/-- A Gaussian whose center moves at bounded speed on a compact positive-time
window is dominated by one fixed, slightly wider Gaussian. -/
theorem exp_neg_moving_center_sq_local_time_le
    {t s d z : ℝ} (ht : 0 < t) (hs : s ∈ Metric.ball t (t / 2)) :
    Real.exp (-(1 / (12 * t)) * (z + d * s) ^ 2) ≤
      Real.exp ((1 / (12 * t)) * d ^ 2 * (3 * t / 2) ^ 2) *
        Real.exp (-(1 / (24 * t)) * z ^ 2) := by
  have hdist := Metric.mem_ball.mp hs
  rw [Real.dist_eq] at hdist
  have hspos : 0 < s := by linarith [(abs_lt.mp hdist).1]
  have hsup : s ≤ 3 * t / 2 := by linarith [(abs_lt.mp hdist).2]
  have hU : 0 ≤ 3 * t / 2 := by positivity
  have hsSq : s ^ 2 ≤ (3 * t / 2) ^ 2 :=
    (sq_le_sq₀ hspos.le hU).2 hsup
  have hdsSq : (d * s) ^ 2 ≤ d ^ 2 * (3 * t / 2) ^ 2 := by
    calc
      (d * s) ^ 2 = d ^ 2 * s ^ 2 := by ring
      _ ≤ d ^ 2 * (3 * t / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsSq (sq_nonneg d)
  have hcenter : z ^ 2 / 2 - (d * s) ^ 2 ≤ (z + d * s) ^ 2 := by
    nlinarith [sq_nonneg (z + 2 * d * s)]
  have ha : 0 ≤ 1 / (12 * t) := by positivity
  have hcenterMul := mul_le_mul_of_nonneg_left hcenter ha
  have hshiftMul := mul_le_mul_of_nonneg_left hdsSq ha
  have harg :
      -(1 / (12 * t)) * (z + d * s) ^ 2 ≤
        (1 / (12 * t)) * d ^ 2 * (3 * t / 2) ^ 2 -
          (1 / (24 * t)) * z ^ 2 := by
    calc
      -(1 / (12 * t)) * (z + d * s) ^ 2 ≤
          (1 / (12 * t)) * (d * s) ^ 2 -
            (1 / (24 * t)) * z ^ 2 := by
        have ht0 : t ≠ 0 := ne_of_gt ht
        field_simp [ht0] at hcenterMul ⊢
        nlinarith
      _ ≤ (1 / (12 * t)) * d ^ 2 * (3 * t / 2) ^ 2 -
            (1 / (24 * t)) * z ^ 2 := by
        simpa only [mul_assoc] using
          sub_le_sub_right hshiftMul ((1 / (24 * t)) * z ^ 2)
  calc
    Real.exp (-(1 / (12 * t)) * (z + d * s) ^ 2) ≤
        Real.exp ((1 / (12 * t)) * d ^ 2 * (3 * t / 2) ^ 2 -
          (1 / (24 * t)) * z ^ 2) := Real.exp_le_exp.mpr harg
    _ = Real.exp ((1 / (12 * t)) * d ^ 2 * (3 * t / 2) ^ 2) *
        Real.exp (-(1 / (24 * t)) * z ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
end Chemotaxis.Paper1
end
end

open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
open scoped Nat NNReal ContDiff
open Chemotaxis
open Chemotaxis.Paper1

theorem solution
    {eta c t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ,
      0 ≤ C ∧
      Integrable
        (fun z : ℝ => C * Real.exp (-(1 / (24 * t)) * z ^ 2)) volume ∧
      ∀ s ∈ Metric.ball t (t / 2), ∀ z : ℝ,
        |weightedMovingHeatGeneratorBase eta c s
          (z + (c - 2 * eta) * s)| ≤
            C * Real.exp (-(1 / (24 * t)) * z ^ 2) := by
  let d : ℝ := c - 2 * eta
  let lam : ℝ := eta ^ 2 - c * eta
  let U : ℝ := 3 * t / 2
  let Etime : ℝ := Real.exp U
  let Egrowth : ℝ := Real.exp (|lam| * U)
  let Eshift : ℝ := Real.exp ((1 / (12 * t)) * d ^ 2 * U ^ 2)
  let Ch : ℝ := 5 * ((1 / t) * (1 / Real.sqrt (2 * Real.pi * t)))
  let Cg : ℝ :=
    (1 / t) * (1 / Real.sqrt (2 * Real.pi * t)) * Real.sqrt (12 * t)
  let Ck : ℝ := 1 / Real.sqrt (2 * Real.pi * t)
  let C : ℝ :=
    Egrowth * (Ch + |d| * (Etime * Cg) + |lam| * (Etime * Ck)) * Eshift
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hEtime : 0 ≤ Etime := by dsimp [Etime]; positivity
  have hEgrowth : 0 ≤ Egrowth := by dsimp [Egrowth]; positivity
  have hEshift : 0 ≤ Eshift := by dsimp [Eshift]; positivity
  have hCh : 0 ≤ Ch := by dsimp [Ch]; positivity
  have hCg : 0 ≤ Cg := by dsimp [Cg]; positivity
  have hCk : 0 ≤ Ck := by dsimp [Ck]; positivity
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_, ?_⟩
  · have hb : 0 < 1 / (24 * t) := by positivity
    exact (integrable_exp_neg_mul_sq hb).const_mul C
  · intro s hs z
    have hdist := Metric.mem_ball.mp hs
    rw [Real.dist_eq] at hdist
    have hspos : 0 < s := by linarith [(abs_lt.mp hdist).1]
    have hsup : s ≤ U := by
      dsimp [U]
      linarith [(abs_lt.mp hdist).2]
    let w : ℝ := z + d * s
    let em : ℝ := Real.exp (-(1 / (12 * t)) * w ^ 2)
    let ef : ℝ := Real.exp (-(1 / (24 * t)) * z ^ 2)
    have hem : 0 ≤ em := by dsimp [em]; positivity
    have hef : 0 ≤ ef := by dsimp [ef]; positivity
    have hgrowth : weightedMovingHeatGrowth eta c s ≤ Egrowth := by
      unfold weightedMovingHeatGrowth
      dsimp [Egrowth, lam]
      apply Real.exp_le_exp.mpr
      calc
        (eta ^ 2 - c * eta) * s ≤ |eta ^ 2 - c * eta| * s :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hspos.le
        _ ≤ |eta ^ 2 - c * eta| * U :=
          mul_le_mul_of_nonneg_left hsup (abs_nonneg _)
    have hhess :
        |deriv (fun u : ℝ => deriv (fun q : ℝ => heatKernel s q) u) w| ≤
          Ch * em := by
      simpa only [Ch, em, w] using
        (Chemotaxis.Paper1.ConvLeibniz.abs_secondDeriv_heatKernel_local_time_le
          ht hs w)
    have hgradModified :=
      abs_wholeLineModifiedHeatGradientKernel_local_time_le ht hs w
    have hexpTime : Real.exp s ≤ Etime := by
      dsimp [Etime]
      exact Real.exp_le_exp.mpr hsup
    have hgrad :
        |deriv (fun q : ℝ => heatKernel s q) w| ≤ Etime * Cg * em := by
      calc
        |deriv (fun q : ℝ => heatKernel s q) w| =
            Real.exp s * |wholeLineModifiedHeatGradientKernel s w| := by
          unfold wholeLineModifiedHeatGradientKernel
          rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc,
            ← Real.exp_add]
          norm_num
        _ ≤ Etime * (Cg * em) :=
          mul_le_mul hexpTime (by simpa only [Cg, em] using hgradModified)
            (abs_nonneg _) hEtime
        _ = Etime * Cg * em := by ring
    have hkernelModified :=
      abs_wholeLineModifiedHeatKernel_local_time_le ht hs w
    have hweakExp :
        Real.exp (-(1 / (6 * t)) * w ^ 2) ≤ em := by
      dsimp [em]
      apply Real.exp_le_exp.mpr
      have hwSq : 0 ≤ w ^ 2 := sq_nonneg _
      have ht0 : t ≠ 0 := ne_of_gt ht
      field_simp [ht0]
      nlinarith
    have hkernelModified' :
        |wholeLineModifiedHeatKernel s w| ≤ Ck * em :=
      hkernelModified.trans
        (mul_le_mul_of_nonneg_left hweakExp hCk)
    have hkernel : |heatKernel s w| ≤ Etime * Ck * em := by
      calc
        |heatKernel s w| = Real.exp s * |wholeLineModifiedHeatKernel s w| := by
          unfold wholeLineModifiedHeatKernel
          rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc,
            ← Real.exp_add]
          norm_num
        _ ≤ Etime * (Ck * em) :=
          mul_le_mul hexpTime hkernelModified' (abs_nonneg _) hEtime
        _ = Etime * Ck * em := by ring
    have hinside :
        |deriv (fun u : ℝ => deriv (fun q : ℝ => heatKernel s q) u) w +
            d * deriv (fun q : ℝ => heatKernel s q) w +
            lam * heatKernel s w| ≤
          (Ch + |d| * (Etime * Cg) + |lam| * (Etime * Ck)) * em := by
      calc
        _ ≤
            |deriv (fun u : ℝ => deriv (fun q : ℝ => heatKernel s q) u) w| +
              |d| * |deriv (fun q : ℝ => heatKernel s q) w| +
              |lam| * |heatKernel s w| := by
          calc
            _ ≤
                |deriv (fun u : ℝ => deriv (fun q : ℝ => heatKernel s q) u) w| +
                  |d * deriv (fun q : ℝ => heatKernel s q) w| +
                  |lam * heatKernel s w| :=
              (abs_add_le _ _).trans
                (add_le_add (abs_add_le _ _) le_rfl)
            _ = _ := by rw [abs_mul, abs_mul]
        _ ≤ Ch * em + |d| * (Etime * Cg * em) +
              |lam| * (Etime * Ck * em) := by
          exact add_le_add (add_le_add hhess
            (mul_le_mul_of_nonneg_left hgrad (abs_nonneg d)))
            (mul_le_mul_of_nonneg_left hkernel (abs_nonneg lam))
        _ = (Ch + |d| * (Etime * Cg) + |lam| * (Etime * Ck)) * em := by
          ring
    have hmove : em ≤ Eshift * ef := by
      simpa only [em, ef, Eshift, w, d, U] using
        (exp_neg_moving_center_sq_local_time_le
          (t := t) (s := s) (d := c - 2 * eta) (z := z) ht hs)
    have hgrowthNN : 0 ≤ weightedMovingHeatGrowth eta c s := by
      unfold weightedMovingHeatGrowth
      positivity
    unfold weightedMovingHeatGeneratorBase
    rw [abs_mul, abs_of_nonneg hgrowthNN]
    change weightedMovingHeatGrowth eta c s *
        |deriv (fun u : ℝ => deriv (fun q : ℝ => heatKernel s q) u) w +
          d * deriv (fun q : ℝ => heatKernel s q) w + lam * heatKernel s w| ≤
      C * ef
    calc
      _ ≤ Egrowth *
          ((Ch + |d| * (Etime * Cg) + |lam| * (Etime * Ck)) * em) :=
        mul_le_mul hgrowth hinside (abs_nonneg _) hEgrowth
      _ ≤ Egrowth *
          ((Ch + |d| * (Etime * Cg) + |lam| * (Etime * Ck)) *
            (Eshift * ef)) := by
        gcongr
      _ = C * ef := by
        dsimp [C]
        ring
