-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.strict_nonbipartite_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:48:58.972524+00:00
-- url     : https://prove2.me/submissions/af53bad3-f81b-486a-895d-40bc2daac7fe

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem solution (n chi : Nat) (hn : 5 ≤ n) (hchi : 3 ≤ chi) :
    ((n - chi) * (n - chi)) / 8 < ((n - 2) * (n - 2)) / 8 := by
  have hle : n - chi ≤ n - 3 := by omega
  have hsq1 : (n - chi) * (n - chi) ≤ (n - 3) * (n - 3) := Nat.mul_le_mul hle hle
  cases Nat.decEq n 5 with
  | isTrue h5 =>
    subst h5
    have h4 : (5 - 3) * (5 - 3) = 4 := rfl
    have h9 : (5 - 2) * (5 - 2) = 9 := rfl
    rw [h4] at hsq1
    rw [h9]
    omega
  | isFalse hne5 =>
    cases Nat.decEq n 6 with
    | isTrue h6 =>
      subst h6
      have h9 : (6 - 3) * (6 - 3) = 9 := rfl
      have h16 : (6 - 2) * (6 - 2) = 16 := rfl
      rw [h9] at hsq1
      rw [h16]
      omega
    | isFalse hne6 =>
      have hn7 : 7 ≤ n := by omega
      have hs : n - 2 = (n - 3) + 1 := by omega
      have h8 : (n - 3) * (n - 3) + 8 ≤ (n - 2) * (n - 2) := by
        rw [hs, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      omega
