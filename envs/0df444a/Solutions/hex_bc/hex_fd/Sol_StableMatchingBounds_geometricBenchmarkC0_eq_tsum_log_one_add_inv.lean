-- Prove2me | solution 1 for StableMatchingBounds.geometricBenchmarkC0_eq_tsum_log_one_add_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:44:50.241485+00:00
-- url     : https://prove2.me/submissions/d10e091a-a45d-4657-a584-d8b03dd3b225

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Notation
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_11.hex_4d.Def_StableMatchingBounds_Numerics_GeometricBenchmark
import Definitions.hex_ff.hex_1b.Def_StableMatchingBounds_Numerics_LogApproximation
open Filter Topology Asymptotics
open StableMatchingBounds

theorem solution :
    geometricBenchmarkC0 =
      ∑' k : ℕ, 2 * Real.log (1 + 1 / ((k : ℝ) + 1)) / ((k : ℝ) + 3) := by
  set A : ℕ → ℝ := fun k => 2 * Real.log (k + 1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ)) with hA
  set B : ℕ → ℝ := fun k => 2 * Real.log (1 + 1 / ((k : ℝ) + 1)) / ((k : ℝ) + 3) with hB
  have hAnn : ∀ k, 0 ≤ A k := fun k => by
    simp only [hA]
    have : 0 ≤ Real.log ((k:ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
    positivity
  have hBnn : ∀ k, 0 ≤ B k := fun k => by
    simp only [hB]
    have h0 : 0 ≤ 1 / ((k:ℝ) + 1) := by positivity
    have : 0 ≤ Real.log (1 + 1 / ((k:ℝ) + 1)) := Real.log_nonneg (by linarith)
    positivity
  have hBs : Summable B := by
    have hg : Summable (fun k : ℕ => 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).mul_left 2
    refine Summable.of_nonneg_of_le hBnn (fun k => ?_) hg
    simp only [hB]
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : Real.log (1 + 1 / ((k:ℝ) + 1)) ≤ 1 / ((k:ℝ) + 1) := by
      have := Real.log_le_sub_one_of_pos (x := 1 + 1 / ((k:ℝ) + 1)) (by positivity)
      linarith
    push_cast
    calc 2 * Real.log (1 + 1 / ((k:ℝ) + 1)) / ((k:ℝ) + 3)
        ≤ 2 * (1 / ((k:ℝ) + 1)) / ((k:ℝ) + 3) := by gcongr
      _ ≤ 2 * (1 / ((k:ℝ) + 1) ^ 2) := by
        rw [div_le_iff₀ (by positivity)]
        have : 2 * (1 / ((k:ℝ) + 1) ^ 2) * ((k:ℝ) + 3) - 2 * (1 / ((k:ℝ) + 1)) = 4 * (1 / ((k:ℝ) + 1) ^ 2) := by
          field_simp; ring
        have h3 : 0 ≤ 4 * (1 / ((k:ℝ) + 1) ^ 2) := by positivity
        linarith
  have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range n, A k =
      ∑ k ∈ Finset.range n, B k - 2 * Real.log ((n:ℝ) + 1) / ((n:ℝ) + 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp only [hA, hB]
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have e : Real.log (1 + 1 / ((n:ℝ) + 1)) = Real.log ((n:ℝ) + 1 + 1) - Real.log ((n:ℝ) + 1) := by
        rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
      rw [e]; push_cast
      have e2 : (n:ℝ) + 1 + 1 = n + 2 := by ring
      have e3 : (n:ℝ) + 1 + 2 = n + 3 := by ring
      rw [e2, e3]
      field_simp
      ring
  have hlim : Tendsto (fun n : ℕ => 2 * Real.log ((n:ℝ) + 1) / ((n:ℝ) + 2)) atTop (𝓝 0) := by
    have h := Real.isLittleO_log_id_atTop
    have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := h.tendsto_div_nhds_zero
    have h3 : Tendsto (fun n : ℕ => (n:ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h4 := (h2.comp h3)
    have h5 : Tendsto (fun n : ℕ => Real.log ((n:ℝ) + 2) / ((n:ℝ) + 2)) atTop (𝓝 0) := h4
    have hle : ∀ n : ℕ, 0 ≤ 2 * Real.log ((n:ℝ) + 1) / ((n:ℝ) + 2) := fun n => by
      have : 0 ≤ Real.log ((n:ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
      positivity
    have hup : ∀ n : ℕ, 2 * Real.log ((n:ℝ) + 1) / ((n:ℝ) + 2) ≤ 2 * (Real.log ((n:ℝ) + 2) / ((n:ℝ) + 2)) := fun n => by
      have : Real.log ((n:ℝ) + 1) ≤ Real.log ((n:ℝ) + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [← mul_div_assoc]; gcongr
    have h6 := h5.const_mul 2
    simp only [mul_zero] at h6
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6 hle hup
  have hAB : Tendsto (fun n => ∑ k ∈ Finset.range n, A k) atTop (𝓝 (∑' k, B k)) := by
    have := hBs.hasSum.tendsto_sum_nat.sub hlim
    simp only [sub_zero] at this
    refine this.congr (fun n => ?_)
    rw [hpart]
  have hAs : HasSum A (∑' k, B k) := (hasSum_iff_tendsto_nat_of_nonneg hAnn _).mpr hAB
  exact hAs.tsum_eq
