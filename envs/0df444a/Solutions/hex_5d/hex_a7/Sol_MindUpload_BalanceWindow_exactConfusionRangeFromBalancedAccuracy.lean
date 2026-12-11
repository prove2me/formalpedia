-- Prove2me | solution 1 for MindUpload.BalanceWindow.exactConfusionRangeFromBalancedAccuracy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:56:41.600695+00:00
-- url     : https://prove2.me/submissions/c60096ca-18ba-477c-a9c2-08e9efd93b80

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib

theorem solution
    (p n K L U x : ℤ) (_hp : 0 < p) (hn : p < n) :
    (0 ≤ x ∧ x ≤ p ∧ 0 ≤ K-x ∧ K-x ≤ n ∧
      L ≤ n*x + p*(K-x) ∧ n*x + p*(K-x) < U) ↔
    max (max 0 (K-n)) ((L-p*K+(n-p)-1)/(n-p)) ≤ x ∧
      x ≤ min (min p K) ((U-1-p*K)/(n-p)) := by
  have hm : 0 < n - p := by omega
  have h1 : (L-p*K+(n-p)-1)/(n-p) ≤ x ↔ L-p*K+(n-p)-1 < (x+1)*(n-p) :=
    by rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hm]
  have h2 : x ≤ (U-1-p*K)/(n-p) ↔ x*(n-p) ≤ U-1-p*K := Int.le_ediv_iff_mul_le hm
  simp only [max_le_iff, le_min_iff, h1, h2]
  constructor
  · rintro ⟨a, b, c, d, e, f⟩
    refine ⟨⟨⟨a, by omega⟩, by nlinarith⟩, ⟨b, by omega⟩, by nlinarith⟩
  · rintro ⟨⟨⟨a, b⟩, c⟩, ⟨d, e⟩, f⟩
    refine ⟨a, d, by omega, by omega, by nlinarith, by nlinarith⟩
