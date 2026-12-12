-- Prove2me | solution 1 for FoldedCubeStarConesSNF.fc_kmax_lt_N
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:17:49.115034+00:00
-- url     : https://prove2.me/submissions/0e53c2df-5b06-4758-909d-8d9660d8e16a

import Theorems.hex_8c.hex_55.Thm_FoldedCubeStarConesSNF_mul_le_mul_both
import Theorems.hex_0c.hex_4e.Thm_FoldedCubeStarConesSNF_pow2_gt_d_plus_2

open FoldedCubeStarConesSNF

theorem solution (d m : Nat) (hd : 3 ≤ d) (hm : 2 ≤ m) :
    (d + 1) + m + (d + 1) * m < 2 ^ d * (m + 1) - 1 := by
  have hgt : d + 2 < 2 ^ d := pow2_gt_d_plus_2 d hd
  have hle : d + 3 ≤ 2 ^ d := by omega
  have hmul : (d + 3) * (m + 1) ≤ 2 ^ d * (m + 1) := mul_le_mul_both hle (Nat.le_refl _)
  have hexp : (d + 3) * (m + 1) = (d + 1) + m + (d + 1) * m + 2 + m := by
    have h1 : (d + 3) * (m + 1) = d * (m + 1) + 3 * (m + 1) := Nat.add_mul d 3 (m + 1)
    have h2 : d * (m + 1) = d * m + d := by rw [Nat.mul_add d m 1, Nat.mul_one]
    have h3 : (d + 1) * m = d * m + m := by rw [Nat.add_mul d 1 m, Nat.one_mul]
    omega
  omega
