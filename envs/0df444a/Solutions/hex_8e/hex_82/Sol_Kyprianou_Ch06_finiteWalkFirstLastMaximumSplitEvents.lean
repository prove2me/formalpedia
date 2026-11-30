-- Prove2me | solution 1 for Kyprianou.Ch06.finiteWalkFirstLastMaximumSplitEvents
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:51:11.545145+00:00
-- url     : https://prove2.me/submissions/1b028bb3-d055-4ee9-b885-8d69d1fc8524

import Mathlib.Data.Real.Basic
set_option autoImplicit false

/-- Split first and last maximum events into the two increment blocks. -/
theorem solution (S : Nat → Real) (k l : Nat) :
    (((∀ j : Nat, j < k → S j < S k) ∧
      (∀ j : Nat, j ≤ k+l → S j ≤ S k)) ↔
      ((∀ j : Nat, j < k → S j < S k) ∧
       (∀ j : Nat, 0 < j → j ≤ l → S (k+j) - S k ≤ 0))) ∧
    (((∀ j : Nat, j ≤ k+l → S j ≤ S k) ∧
      (∀ j : Nat, k < j → j ≤ k+l → S j < S k)) ↔
      ((∀ j : Nat, j < k → S j ≤ S k) ∧
       (∀ j : Nat, 0 < j → j ≤ l → S (k+j) - S k < 0))) := by
  constructor
  · constructor
    · rintro ⟨hstrict, hmax⟩
      refine ⟨hstrict, ?_⟩
      intro j _ hjl
      exact sub_nonpos.mpr (hmax (k+j) (by omega))
    · rintro ⟨hstrict, hafter⟩
      refine ⟨hstrict, ?_⟩
      intro j hj
      rcases lt_trichotomy j k with h | h | h
      · exact (hstrict j h).le
      · rw [h]
      · have h3 := hafter (j-k) (by omega) (by omega)
        rw [show k + (j-k) = j by omega] at h3
        exact sub_nonpos.mp h3
  · constructor
    · rintro ⟨hmax, hstrict⟩
      refine ⟨fun j hj => hmax j (by omega), ?_⟩
      intro j hj hjl
      exact sub_neg.mpr (hstrict (k+j) (by omega) (by omega))
    · rintro ⟨hbefore, hafter⟩
      constructor
      · intro j hj
        rcases lt_trichotomy j k with h | h | h
        · exact hbefore j h
        · rw [h]
        · have h3 := hafter (j-k) (by omega) (by omega)
          rw [show k+(j-k)=j by omega] at h3
          exact (sub_neg.mp h3).le
      · intro j h hj
        have h3 := hafter (j-k) (by omega) (by omega)
        rw [show k+(j-k)=j by omega] at h3
        exact sub_neg.mp h3
