-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.others_avg
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:25:39.957635+00:00
-- url     : https://prove2.me/submissions/9ba56567-e11f-4c73-8f08-b46f0067a586

import Mathlib
set_option autoImplicit false
theorem solution (U : Finset ℤ) (w : ℤ → ℝ) (hw : ∀ s ∈ U, 0 ≤ w s) (c : ℤ) (D : ℝ)
    (hD1 : 1 ≤ D) (hD : ∀ s ∈ U, ((s - c).natAbs : ℝ) ≤ D) (Pr : Finset ℕ) (P : ℕ) (hP : 2 ≤ P)
    (hPr : ∀ q ∈ Pr, q.Prime ∧ P ≤ q) :
    ∑ q ∈ Pr, ∑ s ∈ U.filter (fun s => s ≠ c ∧ (q : ℤ) ∣ s - c), w s ≤
      (∑ s ∈ U, w s) * (Real.log D / Real.log P) := by
  have hPr1 : (1 : ℝ) < P := by exact_mod_cast (show 1 < P by omega)
  have hlogP : 0 < Real.log P := Real.log_pos hPr1
  have one : ∀ s ∈ U, ((Pr.filter (fun q : ℕ => s ≠ c ∧ (q : ℤ) ∣ s - c)).card : ℝ) ≤
      Real.log D / Real.log P := by
    intro s hs
    by_cases hcc : s = c
    · have : Pr.filter (fun q : ℕ => s ≠ c ∧ (q : ℤ) ∣ s - c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro q _ h; exact h.1 hcc
      rw [this, Finset.card_empty, Nat.cast_zero]
      exact div_nonneg (Real.log_nonneg hD1) hlogP.le
    · set S := Pr.filter (fun q : ℕ => s ≠ c ∧ (q : ℤ) ∣ s - c)
      have hd : s - c ≠ 0 := sub_ne_zero.mpr hcc
      have hdiv : (∏ q ∈ S, q) ∣ (s - c).natAbs := by
        apply Finset.prod_primes_dvd
        · intro a ha; rw [Finset.mem_filter] at ha; exact (hPr a ha.1).1.prime
        · intro a ha; rw [Finset.mem_filter] at ha; exact Int.natCast_dvd.mp ha.2.2
      have hpos : 0 < (s - c).natAbs := Int.natAbs_pos.mpr hd
      have hpow : P ^ S.card ≤ (s - c).natAbs :=
        (Finset.pow_card_le_prod S id P (fun q hq => by
          rw [Finset.mem_filter] at hq; exact (hPr q hq.1).2)).trans (Nat.le_of_dvd hpos hdiv)
      rw [le_div_iff₀ hlogP, ← Real.log_pow]
      apply Real.log_le_log (by positivity)
      calc ((P : ℝ) ^ S.card) ≤ ((s - c).natAbs : ℝ) := by exact_mod_cast hpow
        _ ≤ D := hD s hs
  have hswap : ∑ q ∈ Pr, ∑ s ∈ U.filter (fun s => s ≠ c ∧ (q : ℤ) ∣ s - c), w s =
      ∑ s ∈ U, ((Pr.filter (fun q : ℕ => s ≠ c ∧ (q : ℤ) ∣ s - c)).card : ℝ) * w s := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q _
    split_ifs <;> simp
  rw [hswap, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro s hs
  rw [mul_comm (w s)]
  exact mul_le_mul_of_nonneg_right (one s hs) (hw s hs)
