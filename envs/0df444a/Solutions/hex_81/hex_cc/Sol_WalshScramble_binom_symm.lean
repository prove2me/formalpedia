-- Prove2me | solution 1 for WalshScramble.binom_symm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:38:17.715229+00:00
-- url     : https://prove2.me/submissions/2948108d-9080-4d72-8747-062437a1262d

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT
import Theorems.hex_5b.hex_02.Thm_WalshScramble_binom_self

open WalshScramble

theorem solution (n k : Nat) (hk : k ≤ n) : binom n k = binom n (n - k) := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_zero]
      exact (binom_self (m + 1)).symm
    | succ j =>
      by_cases hjm : j = m
      · rw [hjm]
        have hsub : m + 1 - (m + 1) = 0 := by omega
        rw [hsub]
        exact binom_self (m + 1)
      · have h1 : m + 1 - (j + 1) = m - j := by omega
        have h2 : m - j = (m - (j + 1)) + 1 := by omega
        rw [h1, h2]
        simp only [binom]
        rw [ih j (by omega), ih (j + 1) (by omega), h2]
        omega
