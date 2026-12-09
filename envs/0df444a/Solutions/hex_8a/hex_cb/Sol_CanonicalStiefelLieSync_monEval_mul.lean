-- Prove2me | solution 1 for CanonicalStiefelLieSync.monEval_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:18:55.383532+00:00
-- url     : https://prove2.me/submissions/cf72e753-e283-4525-ab15-8590e1f553c9

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (a b : Mon4) (x0 x1 x2 x3 : Int) :
    monEval (monMul a b) x0 x1 x2 x3 = monEval a x0 x1 x2 x3 * monEval b x0 x1 x2 x3 := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  simp only [monMul, monEval, Int.pow_add]
  -- ((x0^a0 * x0^b0) * (x1^a1 * x1^b1) * (x2^a2 * x2^b2)) * (x3^a3 * x3^b3)
  have m4 : ∀ p q r s : Int, (p * q) * (r * s) = (p * r) * (q * s) := fun p q r s => by
    rw [Int.mul_assoc, ← Int.mul_assoc q r s, Int.mul_comm q r, Int.mul_assoc r q s, ← Int.mul_assoc]
  rw [m4 (x0 ^ a0) (x0 ^ b0) (x1 ^ a1) (x1 ^ b1)]
  rw [m4 (x0 ^ a0 * x1 ^ a1) (x0 ^ b0 * x1 ^ b1) (x2 ^ a2) (x2 ^ b2)]
  rw [m4 (x0 ^ a0 * x1 ^ a1 * x2 ^ a2) (x0 ^ b0 * x1 ^ b1 * x2 ^ b2) (x3 ^ a3) (x3 ^ b3)]
