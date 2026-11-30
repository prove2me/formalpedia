-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.cong_overcount
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:33:29.025473+00:00
-- url     : https://prove2.me/submissions/64cd43d1-7c38-4cd3-b9d1-e5fd84b367e0

import Mathlib
set_option autoImplicit false
theorem solution (P : Finset (ℤ × ℤ)) (p c : ℤ) :
    (P.filter (fun x => (x.1 + x.2) % p = c % p)).card =
      (P.filter (fun x => x.1 + x.2 = c)).card +
        (P.filter (fun x => x.1 + x.2 ≠ c ∧ (x.1 + x.2) % p = c % p)).card := by
  have h := Finset.card_filter_add_card_filter_not
    (s := P.filter (fun x : ℤ × ℤ => (x.1 + x.2) % p = c % p))
    (p := fun x : ℤ × ℤ => x.1 + x.2 = c)
  simp only [Finset.filter_filter] at h
  have e1 : P.filter (fun x => (x.1 + x.2) % p = c % p ∧ x.1 + x.2 = c) =
      P.filter (fun x => x.1 + x.2 = c) := by
    apply Finset.filter_congr
    intro x _
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h], h⟩
  have e2 : P.filter (fun x => (x.1 + x.2) % p = c % p ∧ ¬ x.1 + x.2 = c) =
      P.filter (fun x => x.1 + x.2 ≠ c ∧ (x.1 + x.2) % p = c % p) :=
    Finset.filter_congr (fun x _ => and_comm)
  rw [e1, e2] at h
  omega
