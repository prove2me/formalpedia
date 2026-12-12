-- Prove2me | solution 1 for FoldedCubeStarConesSNF.mul_le_mul_both
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:17:12.055653+00:00
-- url     : https://prove2.me/submissions/139f5b18-687c-4606-ac49-15b7da682ad1

import Mathlib.Tactic

theorem solution {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.mul_le_mul h1 h2
