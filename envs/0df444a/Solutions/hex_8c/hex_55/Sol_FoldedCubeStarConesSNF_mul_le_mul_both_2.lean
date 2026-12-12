-- Prove2me | solution 2 for FoldedCubeStarConesSNF.mul_le_mul_both
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:17:21.074885+00:00
-- url     : https://prove2.me/submissions/cdad5501-adab-487b-bb46-a149bc4c43f5

theorem solution {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (Nat.mul_le_mul_right c h1) (Nat.mul_le_mul_left b h2)
