-- Prove2me | solution 1 for BlumeMayle2026.corollary2
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T04:35:59.788984+00:00
-- url     : https://prove2.me/submissions/096f2120-9135-4191-9f73-d43b2bf0ffab

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Theorems.hex_3e.hex_a6.Thm_BlumeMayle2026_theorem1
import Mathlib

open BlumeMayle2026

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

theorem solution (n : ℕ) (hnc : IsComposite n) (hn : Squarefree n) (hnh : Squarefree (n + 12)) :
    Jump n 12 ↔ ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime ∧
      n = p * (p + 8) := by
  have T := theorem1 n 12 (by norm_num) (by norm_num) hn hnc hnh
  have := hnc.1
  constructor
  · intro hj
    -- A prime `n + 12` would give `φ(n) = n - 1`, impossible for composite `n`.
    have hm : ¬ (n + 12).Prime := fun hp => by
      have := hj.1 ▸ Nat.totient_prime hp
      exact hnc.2 ((Nat.totient_eq_iff_prime (by omega)).1 (by omega))
    obtain ⟨p, a, b, hba, hb, hp, h1, h2, h3, hn', hnh'⟩ := (T ⟨by omega, hm⟩).1.1 hj
    have := (T ⟨by omega, hm⟩).2.1 p a b hba hn' hnh'
    have : a ^ 2 = b ^ 2 + 12 := by omega
    have : b ≤ 5 := by nlinarith [Nat.pow_le_pow_left (by omega : b + 1 ≤ a) 2]
    have : a ≤ 7 := by nlinarith
    obtain ⟨rfl, rfl⟩ : a = 4 ∧ b = 2 := by interval_cases b <;> interval_cases a <;> omega
    exact ⟨p, hp, h1, h2, h3, hn'⟩
  · rintro ⟨p, hp, h1, h2, h3, rfl⟩
    have e : p * (p + 8) + 12 = (p + 2) * (p + 6) := by ring
    exact (T ⟨by omega, by rw [e]; exact Nat.not_prime_mul (by omega) (by omega)⟩).1.2
      ⟨p, 4, 2, by norm_num, by norm_num, hp, h1, h2, h3, rfl, e⟩
