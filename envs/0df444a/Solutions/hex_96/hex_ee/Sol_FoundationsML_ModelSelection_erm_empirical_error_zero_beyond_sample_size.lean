-- Prove2me | solution 1 for FoundationsML.ModelSelection.erm_empirical_error_zero_beyond_sample_size
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:55:33.796788+00:00
-- url     : https://prove2.me/submissions/6ac6cdb3-75f4-4761-975f-97c30d782452

import Mathlib
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open Classical

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} {m : ℕ} (S : Fin m → X) (c : X → Y) (hERM : ℕ → X → Y)
    (hdec : ∀ k, 1 ≤ k → 0 < EmpiricalError S c (hERM k) →
      EmpiricalError S c (hERM (k + 1)) < EmpiricalError S c (hERM k))
    (hmono : ∀ k, 1 ≤ k → EmpiricalError S c (hERM (k + 1)) ≤ EmpiricalError S c (hERM k)) :
    ∀ n, m + 1 ≤ n → EmpiricalError S c (hERM n) = 0 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; intro n _; simp [EmpiricalError]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set C : ℕ → ℕ := fun k => (Finset.univ.filter (fun i : Fin m => hERM k (S i) ≠ c (S i))).card
    with hC
  have hE : ∀ k, EmpiricalError S c (hERM k) = (C k : ℝ) / m := fun k => rfl
  have hCle : ∀ k, C k ≤ m := fun k => by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) _
  have step : ∀ k, 1 ≤ k → (0 < C k → C (k + 1) < C k) ∧ C (k + 1) ≤ C k := by
    intro k hk
    refine ⟨fun hpos => ?_, ?_⟩
    · have h1 := hdec k hk (by rw [hE]; exact div_pos (by exact_mod_cast hpos) hmR)
      rw [hE, hE] at h1
      exact_mod_cast (div_lt_div_iff_of_pos_right hmR).mp h1
    · have h2 := hmono k hk
      rw [hE, hE] at h2
      exact_mod_cast (div_le_div_iff_of_pos_right hmR).mp h2
  have bound : ∀ j, C (1 + j) ≤ m - j := by
    intro j
    induction j with
    | zero => simpa using hCle 1
    | succ j ih =>
      have hs := step (1 + j) (by omega)
      rw [show 1 + (j + 1) = 1 + j + 1 by ring]
      by_cases hp : 0 < C (1 + j)
      · have := hs.1 hp; omega
      · have := hs.2; omega
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = 1 + j := ⟨n - 1, by omega⟩
  have : C (1 + j) = 0 := by have := bound j; omega
  rw [hE, this]; simp
