-- Prove2me | solution 2 for SubtractionSolitonCore.validSg3Prefix_sound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:57:24.528746+00:00
-- url     : https://prove2.me/submissions/f5e806af-c7fb-4f1a-bd5b-b46293646823

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78
import Theorems.hex_f0.hex_94.Thm_SubtractionSolitonCore_validSg3Prefix_elem

open SubtractionSolitonCore

theorem solution (b c : Nat) (tab : List Nat) (M : Nat)
    (h : validSg3Prefix b c tab M = true) :
    ∀ n, n < M → tab.getD n 99 = sg3 b c n := by
  have hall_entry := validSg3Prefix_elem b c tab M h
  have hstr : ∀ N m, m ≤ N → m < M → tab.getD m 99 = sg3 b c m := by
    intro N
    induction N with
    | zero =>
      intro m hm hlt
      have hm0 : m = 0 := by omega
      subst hm0
      have he := hall_entry 0 hlt
      unfold validSg3Entry at he
      unfold sg3
      simp at he ⊢
      exact he
    | succ N ih =>
      intro m hm hlt
      by_cases hle : m ≤ N
      · exact ih m hle hlt
      · have hmeq : m = N + 1 := by omega
        subst hmeq
        have he := hall_entry (N + 1) hlt
        unfold validSg3Entry at he
        have hnz : ((N + 1) == 0) = false := by simp
        simp only [hnz, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at he
        unfold sg3
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
        rw [he]
        have h1 : tab.getD (N + 1 - 1) 99 = sg3 b c (N + 1 - 1) := ih (N + 1 - 1) (by omega) (by omega)
        have h2 : (if 1 ≤ b ∧ b ≤ N + 1 then tab.getD (N + 1 - b) 99 else 99) =
                  (if 1 ≤ b ∧ b ≤ N + 1 then sg3 b c (N + 1 - b) else 99) := by
          split
          · rename_i hb
            exact ih (N + 1 - b) (by omega) (by omega)
          · rfl
        have h3 : (if 1 ≤ c ∧ c ≤ N + 1 then tab.getD (N + 1 - c) 99 else 99) =
                  (if 1 ≤ c ∧ c ≤ N + 1 then sg3 b c (N + 1 - c) else 99) := by
          split
          · rename_i hc
            exact ih (N + 1 - c) (by omega) (by omega)
          · rfl
        rw [h1, h2, h3]
  intro n hn
  exact hstr n n (Nat.le_refl n) hn
