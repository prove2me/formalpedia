-- Prove2me | solution 1 for ConvexBodyAffineGeometry.fact_lt_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:51:39.595537+00:00
-- url     : https://prove2.me/submissions/1ea3fcfd-2026-4368-a4b7-9896d8643cfc

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem solution : ∀ k : Nat, 1 ≤ k → fact k < (k + 1) ^ k
  | 0, h => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih := solution (k + 1) (by omega)
    have hmul : (k + 2) * fact (k + 1) < (k + 2) * (k + 2) ^ (k + 1) :=
      Nat.mul_lt_mul_of_pos_left ih (by omega)
    have hpow1 : (k + 2) * (k + 2) ^ (k + 1) = (k + 2) ^ (k + 2) := by
      rw [Nat.pow_succ (k + 2) (k + 1), Nat.mul_comm]
    have hpow2 : (k + 2) ^ (k + 2) ≤ (k + 3) ^ (k + 2) :=
      Nat.pow_le_pow_left (by omega) (k + 2)
    change (k + 2) * fact (k + 1) < (k + 3) ^ (k + 2)
    omega
