-- Prove2me | solution 1 for seed_bb1_max_halting_time
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T02:11:22.066566+00:00
-- url     : https://prove2.me/submissions/499c4a41-7b44-47d1-9b2d-9f279168f220

import Mathlib
import Definitions.hex_ff.hex_cd.Def_seed_bb1_progress_core
open SeedBB1

theorem solution :
    (∃ M : Machine, FirstHaltsAt M 1) ∧
    ∀ (M : Machine) (k : Nat), FirstHaltsAt M k → k ≤ 1 := by
  constructor
  · refine ⟨encode true, ?_, ?_⟩
    · simp [run, step, initial, encode]
    · intro j hj
      have : j = 0 := by omega
      subst this; rfl
  · intro M k ⟨hk, hlt⟩
    by_contra hk1
    push Not at hk1
    have h1 := hlt 1 (by omega)
    have hstop : M.onZero.stop = false := by
      simpa [run, step, initial] using h1
    have inv : ∀ n, ahead M (run M n) := by
      intro n
      induction n with
      | zero =>
        refine ⟨rfl, fun i _ => rfl⟩
      | succ n ih =>
        obtain ⟨hh, ht⟩ := ih
        have hhead : (run M n).tape (run M n).head = false := by
          apply ht; split_ifs <;> exact le_refl _
        refine ⟨?_, ?_⟩
        · simp [run, step, hh, hhead, hstop]
        · intro i hi
          by_cases hr : M.onZero.right
          · simp only [run, step, hh, hhead, hr] at hi ⊢
            simp at hi ⊢
            rw [hr] at hi; simp at hi
            rw [if_neg (by omega)]
            apply ht; simp [hr]; omega
          · simp only [run, step, hh, hhead, hr] at hi ⊢
            simp at hi ⊢
            simp [hr] at hi
            rw [if_neg (by omega)]
            apply ht; simp [hr]; omega
    have := (inv k).1
    rw [hk] at this
    exact Bool.noConfusion this
