-- Prove2me | solution 1 for CatalyticLib.logBudget_facts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T21:16:42.041567+00:00
-- url     : https://prove2.me/submissions/29a61d8f-0e96-495a-b996-ee338a522056

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_5d.hex_80.Def_CatalyticLib_Macros

open CatalyticLib CatalyticMatching.General CatalyticMatching.Impl

theorem solution (m : ℕ) :
    m + 2 < 2 ^ logBudget m ∧ 2 ^ logBudget m ≤ 2 * (m + 2) ∧ logBudget m ≤ m + 2 ∧
    2 ≤ logBudget m ∧ 1 ≤ Nat.log 2 (logBudget m) ∧
    Nat.log 2 (logBudget m) ≤ logBudget m ∧
    Nat.log 2 (logBudget m + 2) ≤ Nat.log 2 (logBudget m) + 1 := by
  have h1 : m + 2 < 2 ^ logBudget m := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 2 ^ logBudget m ≤ 2 * (m + 2) := by
    unfold logBudget
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (show m + 2 ≠ 0 by omega)
    omega
  have h3 : logBudget m ≤ m + 2 := by
    have := Nat.log_lt_self 2 (show m + 2 ≠ 0 by omega)
    unfold logBudget; omega
  have h4 : 2 ≤ logBudget m := by
    have : 1 ≤ Nat.log 2 (m + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    unfold logBudget; omega
  have h5 : 1 ≤ Nat.log 2 (logBudget m) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h6 := Nat.log_le_self 2 (logBudget m)
  have h7 : Nat.log 2 (logBudget m + 2) ≤ Nat.log 2 (logBudget m) + 1 := by
    have h := Nat.log_mono_right (b := 2) (show logBudget m + 2 ≤ logBudget m * 2 by omega)
    rwa [Nat.log_mul_base (by norm_num) (by omega)] at h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
