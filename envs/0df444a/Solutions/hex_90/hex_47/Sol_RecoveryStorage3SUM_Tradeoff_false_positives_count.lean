-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.false_positives_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:36:55.156659+00:00
-- url     : https://prove2.me/submissions/574c599a-89d1-4450-b0e7-2deb8a4f380f

import Mathlib
set_option autoImplicit false
theorem solution (A B : Finset ℤ) (Pr : Finset ℕ) (c : ℤ) (D : ℕ)
    (hD : ∀ u : ℤ, u ≠ 0 → (Pr.filter (fun q : ℕ => (q : ℤ) ∣ u)).card ≤ D) :
    ∑ q ∈ Pr, ((A ×ˢ B).filter (fun x => x.1 + x.2 ≠ c ∧ (q : ℤ) ∣ x.1 + x.2 - c)).card ≤
      A.card * B.card * D := by
  have h1 : ∀ q ∈ Pr, ((A ×ˢ B).filter (fun x => x.1 + x.2 ≠ c ∧ (q : ℤ) ∣ x.1 + x.2 - c)).card
      = ∑ x ∈ A ×ˢ B, if x.1 + x.2 ≠ c ∧ (q : ℤ) ∣ x.1 + x.2 - c then 1 else 0 := by
    intro q _
    rw [Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  calc ∑ x ∈ A ×ˢ B, ∑ q ∈ Pr, (if x.1 + x.2 ≠ c ∧ (q : ℤ) ∣ x.1 + x.2 - c then 1 else 0)
      ≤ ∑ _x ∈ A ×ˢ B, D := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : x.1 + x.2 = c
        · simp [hx]
        · have hu : x.1 + x.2 - c ≠ 0 := sub_ne_zero.mpr hx
          calc ∑ q ∈ Pr, (if x.1 + x.2 ≠ c ∧ (q : ℤ) ∣ x.1 + x.2 - c then 1 else 0)
              = ∑ q ∈ Pr, (if (q : ℤ) ∣ x.1 + x.2 - c then 1 else 0) := by
                apply Finset.sum_congr rfl
                intro q _
                simp [hx]
            _ = (Pr.filter (fun q : ℕ => (q : ℤ) ∣ x.1 + x.2 - c)).card := by
                rw [Finset.card_filter]
            _ ≤ D := hD _ hu
    _ = A.card * B.card * D := by
        rw [Finset.sum_const, Finset.card_product, smul_eq_mul]
