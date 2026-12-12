-- Prove2me | solution 1 for PermutationRootsConjTExt.geomSum_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:12:31.464666+00:00
-- url     : https://prove2.me/submissions/f542c6af-7908-4246-9c35-2ceb17612d53

import Definitions.hex_50.hex_1a.Def_PermutationRootsConjTExt_8S4RP1

open PermutationRootsConjTExt

theorem solution (p : Nat) (hp : p ≥ 1) :
    ∀ v : Nat, (p - 1) * geomSum p v + 1 = p ^ (v + 1)
  | 0 => by
      simp [geomSum]
      omega
  | v + 1 => by
      have ih := solution p hp v
      simp only [geomSum, Nat.mul_add]
      have hmul : (p - 1) * p ^ (v + 1) + p ^ (v + 1) = p * p ^ (v + 1) := by
        have h1 : p = (p - 1) + 1 := by omega
        calc
          (p - 1) * p ^ (v + 1) + p ^ (v + 1)
              = (p - 1) * p ^ (v + 1) + 1 * p ^ (v + 1) := by rw [Nat.one_mul]
          _ = ((p - 1) + 1) * p ^ (v + 1) := by rw [← Nat.add_mul]
          _ = p * p ^ (v + 1) := by rw [← h1]
      have hpow : p ^ (v + 1 + 1) = p * p ^ (v + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      omega
