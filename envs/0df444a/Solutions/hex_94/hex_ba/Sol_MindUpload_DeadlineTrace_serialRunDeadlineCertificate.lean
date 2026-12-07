-- Prove2me | solution 1 for MindUpload.DeadlineTrace.serialRunDeadlineCertificate
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T09:06:29.743562+00:00
-- url     : https://prove2.me/submissions/8eb797a6-90fe-4dd7-91b8-6150846df2dc

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

theorem solution
    (n : ℕ) (start : ℤ) (arrival deadline work : ℕ → ℤ)
    (_hwork : ∀ i, i < n → work i ≤ work (i+1)) :
    (∃ finish : ℕ → ℤ, finish 0 = start ∧
      ∀ i, i < n →
        finish i + (work (i+1) - work i) ≤ finish (i+1) ∧
        arrival i + (work (i+1) - work i) ≤ finish (i+1) ∧
        finish (i+1) ≤ deadline i) ↔
    (∀ i, i < n → start + (work (i+1) - work 0) ≤ deadline i) ∧
    (∀ j i, j ≤ i → i < n →
      arrival j + (work (i+1) - work j) ≤ deadline i) := by
  constructor
  · rintro ⟨f, h0, hf⟩
    have A : ∀ i, i < n → start + (work (i+1) - work 0) ≤ f (i+1) := by
      intro i
      induction i with
      | zero => intro hi; have := (hf 0 hi).1; rw [h0] at this; simpa using this
      | succ k ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := (hf (k+1) hi).1
        linarith
    have B : ∀ j i, j ≤ i → i < n → arrival j + (work (i+1) - work j) ≤ f (i+1) := by
      intro j i hji
      induction i, hji using Nat.le_induction with
      | base => intro hi; exact (hf j hi).2.1
      | succ k hk ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := (hf (k+1) hi).1
        linarith
    refine ⟨fun i hi => le_trans (A i hi) (hf i hi).2.2, fun j i hji hi => le_trans (B j i hji hi) (hf i hi).2.2⟩
  · rintro ⟨h1, h2⟩
    let f : ℕ → ℤ := fun i => Nat.rec start (fun k fk => max fk (arrival k) + (work (k+1) - work k)) i
    have f0 : f 0 = start := rfl
    have fs : ∀ k, f (k+1) = max (f k) (arrival k) + (work (k+1) - work k) := fun k => rfl
    have key : ∀ i, f (i+1) = start + (work (i+1) - work 0) ∨
        ∃ j, j ≤ i ∧ f (i+1) = arrival j + (work (i+1) - work j) := by
      intro i
      induction i with
      | zero =>
        rw [fs, f0]
        rcases le_total start (arrival 0) with h | h
        · right; exact ⟨0, le_refl _, by rw [max_eq_right h]⟩
        · left; rw [max_eq_left h]
      | succ k ih =>
        rw [fs (k+1)]
        rcases le_total (f (k+1)) (arrival (k+1)) with h | h
        · right; exact ⟨k+1, le_refl _, by rw [max_eq_right h]⟩
        · rw [max_eq_left h]
          rcases ih with e | ⟨j, hj, e⟩
          · left; rw [e]; omega
          · right; exact ⟨j, by omega, by rw [e]; omega⟩
    refine ⟨f, f0, fun i hi => ⟨?_, ?_, ?_⟩⟩
    · rw [fs]; have := le_max_left (f i) (arrival i); linarith
    · rw [fs]; have := le_max_right (f i) (arrival i); linarith
    · rcases key i with e | ⟨j, hj, e⟩
      · rw [e]; exact h1 i hi
      · rw [e]; exact h2 j i hj hi
