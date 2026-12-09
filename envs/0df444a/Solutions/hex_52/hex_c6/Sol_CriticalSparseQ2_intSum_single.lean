-- Prove2me | solution 1 for CriticalSparseQ2.intSum_single
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:30:39.657561+00:00
-- url     : https://prove2.me/submissions/73576842-92e9-46ee-8ac1-7ed5d5b96eb8

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Theorems.hex_50.hex_d7.Thm_CriticalSparseQ2_intSum_zero

open CriticalSparseQ2

theorem solution : ∀ (m w : Nat) (f : Nat → Int),
    w < m → (∀ k, k < m → k ≠ w → f k = 0) → intSum m f = f w
  | 0, _, _, hw, _ => False.elim (Nat.not_lt_zero _ hw)
  | m + 1, w, f, hw, hzero => by
      simp only [intSum]
      by_cases hwm : w = m
      · subst hwm
        rw [intSum_zero w f (fun k hk => hzero k (Nat.lt_succ_of_lt hk) (Nat.ne_of_lt hk))]
        omega
      · have hw' : w < m := by omega
        rw [solution m w f hw' (fun k hk hne => hzero k (Nat.lt_succ_of_lt hk) hne)]
        rw [hzero m (Nat.lt_succ_self m) (Ne.symm hwm)]
        omega
