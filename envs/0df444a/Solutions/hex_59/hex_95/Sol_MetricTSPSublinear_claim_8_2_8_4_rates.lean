-- Prove2me | solution 1 for MetricTSPSublinear.claim_8_2_8_4_rates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:45:54.032163+00:00
-- url     : https://prove2.me/submissions/fba9a144-7b64-43e1-ae83-4e740c149e61

import Mathlib

theorem solution (Mhat a : ℝ) (hM : 0 < Mhat) (ha : 0 < a) :
    (∀ n : ℝ, 0 < n →
      n * (Mhat * n ^ (-1 + a / 10)) ^ 2 / (Mhat * n ^ (-1 + a / 2)) = Mhat * n ^ (-(3 * a / 10)) ∧
      Mhat * (Mhat * n ^ (-1 + a / 10)) / (Mhat * n ^ (-1 + a / 2)) = Mhat * n ^ (-(2 * a / 5))) ∧
    Filter.Tendsto (fun n : ℕ => Mhat * (n : ℝ) ^ (-(3 * a / 10))) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ => Mhat * (n : ℝ) ^ (-(2 * a / 5))) Filter.atTop (nhds 0) := by
  have lim : ∀ c : ℝ, 0 < c → Filter.Tendsto (fun n : ℕ => Mhat * (n : ℝ) ^ (-c)) Filter.atTop (nhds 0) := by
    intro c hc
    have h := (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
    simpa using h.const_mul Mhat
  refine ⟨?_, lim _ (by positivity), lim _ (by positivity)⟩
  intro n hn
  have hpos : ∀ s : ℝ, 0 < n ^ s := fun s => Real.rpow_pos_of_pos hn s
  have hsq : (n ^ (-1 + a / 10)) ^ 2 = n ^ (2 * (-1 + a / 10)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num; ring_nf
  constructor
  · rw [mul_pow, hsq, div_eq_iff (by have := hpos (-1 + a / 2); positivity)]
    have e : n * (Mhat ^ 2 * n ^ (2 * (-1 + a / 10))) = Mhat ^ 2 * n ^ (1 + 2 * (-1 + a / 10)) := by
      rw [Real.rpow_add hn, Real.rpow_one]; ring
    rw [e]
    have e2 : Mhat * n ^ (-(3 * a / 10)) * (Mhat * n ^ (-1 + a / 2)) =
        Mhat ^ 2 * (n ^ (-(3 * a / 10)) * n ^ (-1 + a / 2)) := by ring
    rw [e2, ← Real.rpow_add hn]; ring_nf
  · rw [div_eq_iff (by have := hpos (-1 + a / 2); positivity)]
    have e2 : Mhat * n ^ (-(2 * a / 5)) * (Mhat * n ^ (-1 + a / 2)) =
        Mhat * (Mhat * (n ^ (-(2 * a / 5)) * n ^ (-1 + a / 2))) := by ring
    rw [e2, ← Real.rpow_add hn]; ring_nf
