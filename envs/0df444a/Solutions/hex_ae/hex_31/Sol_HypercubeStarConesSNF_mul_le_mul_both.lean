-- Prove2me | solution 1 for HypercubeStarConesSNF.mul_le_mul_both
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:18:36.738104+00:00
-- url     : https://prove2.me/submissions/198d5de5-48a4-4233-9ebb-baf4d8e6a1b5

theorem solution {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (Nat.mul_le_mul_right c h1) (Nat.mul_le_mul_left b h2)
