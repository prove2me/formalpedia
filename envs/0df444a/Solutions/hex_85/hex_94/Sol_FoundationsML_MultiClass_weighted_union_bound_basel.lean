-- Prove2me | solution 1 for FoundationsML.MultiClass.weighted_union_bound_basel
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:11:54.834484+00:00
-- url     : https://prove2.me/submissions/68ae4b3d-47b9-40ba-a077-8e79a9dddaaa

import Mathlib

open MeasureTheory Real

theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (E : ℕ → Set Ω) (t : ℝ)
    (ht : 0 ≤ t)
    (hE : ∀ k : ℕ, μ (E k) ≤
      ENNReal.ofReal (Real.exp (-2 * (t + Real.sqrt (Real.log ((k : ℝ) + 1))) ^ 2))) :
    μ (⋃ k, E k) ≤ ENNReal.ofReal (π ^ 2 / 6 * Real.exp (-2 * t ^ 2)) ∧
      π ^ 2 / 6 * Real.exp (-2 * t ^ 2) ≤ 2 * Real.exp (-2 * t ^ 2) := by
  set a : ℕ → ℝ := fun k => Real.exp (-2 * (t + Real.sqrt (Real.log ((k : ℝ) + 1))) ^ 2) with ha
  set b : ℕ → ℝ := fun k => Real.exp (-2 * t ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) with hb
  -- termwise comparison `a k ≤ e^{-2t²} / (k+1)²`
  have hab : ∀ k, a k ≤ b k := by
    intro k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
    have hs := Real.sq_sqrt hlog
    have h1 : -2 * (t + Real.sqrt (Real.log ((k : ℝ) + 1))) ^ 2 ≤
        -2 * t ^ 2 + -2 * Real.log ((k : ℝ) + 1) := by
      nlinarith [Real.sqrt_nonneg (Real.log ((k : ℝ) + 1)), mul_nonneg ht (Real.sqrt_nonneg (Real.log ((k : ℝ) + 1)))]
    calc a k ≤ Real.exp (-2 * t ^ 2 + -2 * Real.log ((k : ℝ) + 1)) := Real.exp_le_exp.2 h1
      _ = b k := by
        rw [Real.exp_add, hb]
        congr 1
        rw [show -2 * Real.log ((k : ℝ) + 1) = Real.log (((k : ℝ) + 1) ^ 2)⁻¹ by
          rw [Real.log_inv, Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
        ring
  -- the Basel sum
  have hz : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at this
    simpa using this
  have hbsum : HasSum b (Real.exp (-2 * t ^ 2) * (π ^ 2 / 6)) := hz.mul_left _
  have ha0 : ∀ k, 0 ≤ a k := fun k => (Real.exp_pos _).le
  have hasum : Summable a := Summable.of_nonneg_of_le ha0 hab hbsum.summable
  have htsum : ∑' k, a k ≤ Real.exp (-2 * t ^ 2) * (π ^ 2 / 6) :=
    hasum.tsum_le_of_sum_le fun s => (Finset.sum_le_sum fun k _ => hab k).trans
      (sum_le_hasSum s (fun k _ => by rw [hb]; positivity) hbsum)
  refine ⟨?_, ?_⟩
  · calc μ (⋃ k, E k) ≤ ∑' k, μ (E k) := measure_iUnion_le _
      _ ≤ ∑' k, ENNReal.ofReal (a k) := ENNReal.tsum_le_tsum hE
      _ = ENNReal.ofReal (∑' k, a k) := (ENNReal.ofReal_tsum_of_nonneg ha0 hasum).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  · have hpi : π ^ 2 < 12 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have := Real.exp_pos (-2 * t ^ 2)
    nlinarith
