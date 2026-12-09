-- Prove2me | solution 1 for DistanceLaplacianCore.wheel_coprime_2n_plus_1_and_2n_minus_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:58:57.241069+00:00
-- url     : https://prove2.me/submissions/05cfeb6f-cbab-4def-870b-9426f6f2a7e8

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem solution (n : Nat) (hn : 2 ≤ n) :
    Nat.gcd (2 * n + 1) (2 * n - 3) = 1 := by
  have hdiff : 2 * n + 1 = 4 + (2 * n - 3) := by omega
  rw [hdiff, Nat.gcd_add_self_left]
  have hodd : (2 * n - 3) % 4 = 1 ∨ (2 * n - 3) % 4 = 3 := by omega
  rw [Nat.gcd_rec]
  rcases hodd with h1 | h3
  · rw [h1]; decide
  · rw [h3]; decide
