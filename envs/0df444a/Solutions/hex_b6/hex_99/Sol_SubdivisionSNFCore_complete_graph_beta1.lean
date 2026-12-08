-- Prove2me | solution 1 for SubdivisionSNFCore.complete_graph_beta1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:22:29.610204+00:00
-- url     : https://prove2.me/submissions/fae3061a-38ee-4d52-b6d6-288b1f3f654d

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem solution (n : Nat) (_hn : n >= 1) :
    (n * (n - 1)) / 2 - (n - 1) = ((n - 1) * (n - 2)) / 2 := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero => rfl
    | succ m =>
      have h : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
        rw [Nat.add_mul, Nat.mul_comm m (m + 1)]
      have hdiv : ((m + 1) * m + 2 * (m + 1)) / 2 = (m + 1) * m / 2 + (m + 1) := by
        omega
      have heq : (m + 2) * (m + 1) / 2 = (m + 1) * m / 2 + (m + 1) := by
        rw [h]; exact hdiv
      have hsub1 : m + 2 - 1 = m + 1 := rfl
      have hsub2 : m + 2 - 2 = m := rfl
      rw [hsub1, hsub2, heq]
      omega
