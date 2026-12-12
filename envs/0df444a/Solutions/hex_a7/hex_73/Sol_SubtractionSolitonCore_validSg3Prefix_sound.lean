-- Prove2me | solution 1 for SubtractionSolitonCore.validSg3Prefix_sound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:57:14.423969+00:00
-- url     : https://prove2.me/submissions/29296adf-c0b5-4956-b11f-65e028cad39d

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem solution (b c : Nat) (tab : List Nat) (M : Nat)
    (h : validSg3Prefix b c tab M = true) :
    ∀ n, n < M → tab.getD n 99 = sg3 b c n := by
  have elem : ∀ M, validSg3Prefix b c tab M = true → ∀ n, n < M → validSg3Entry b c tab n = true := by
    intro M
    induction M with
    | zero => intro _ n hn; omega
    | succ M ih =>
      intro h n hn
      simp only [validSg3Prefix, Bool.and_eq_true] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h1 | h1
      · exact ih h.2 n h1
      · subst h1; exact h.1
  have he := elem M h
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    have hv := he n hn
    unfold validSg3Entry at hv
    rw [sg3]
    by_cases h0 : n = 0
    · subst h0; simpa using hv
    · simp only [h0, if_false, beq_iff_eq] at hv ⊢
      rw [hv]
      have e1 := ih (n-1) (by omega) (by omega)
      have e2 : (if 1 ≤ b ∧ b ≤ n then tab.getD (n - b) 99 else 99) = (if 1 ≤ b ∧ b ≤ n then sg3 b c (n - b) else 99) := by
        by_cases hb : 1 ≤ b ∧ b ≤ n
        · simp only [hb, and_self, if_true]; exact ih (n-b) (by omega) (by omega)
        · simp only [hb, if_false]
      have e3 : (if 1 ≤ c ∧ c ≤ n then tab.getD (n - c) 99 else 99) = (if 1 ≤ c ∧ c ≤ n then sg3 b c (n - c) else 99) := by
        by_cases hb : 1 ≤ c ∧ c ≤ n
        · simp only [hb, and_self, if_true]; exact ih (n-c) (by omega) (by omega)
        · simp only [hb, if_false]
      rw [e1, e2, e3]
