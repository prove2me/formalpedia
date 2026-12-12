-- Prove2me | solution 1 for FoldedCubeStarConesSNF.fc_lucas_universal_square_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:20:50.017263+00:00
-- url     : https://prove2.me/submissions/a0a7b12b-97dd-41a2-982b-4ddffae1e445

import Mathlib
theorem solution (k : Nat) :
    let m := 2 ^ (k + 1)
    let p := 2 ^ k + 1
    let q := 2 ^ (k + 1) + 1
    q * p * (m + 2) * (m + q + 1) = (2 * p * q) * (2 * p * q) := by
  intro m p q
  simp only [m, p, q]
  rw [pow_succ]
  ring
