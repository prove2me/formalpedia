-- Prove2me | solution 1 for SeidelMatrixCore.turan_seidel_multiplicity_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:01:04.17861+00:00
-- url     : https://prove2.me/submissions/5fa2fdec-46f7-4a24-9246-36373561df30

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem solution (n m : Nat) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (n * m - n + 1) + (n - 2) + 1 = n * m := by
  have hle : n ≤ n * m := by
    calc
      n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * m := Nat.mul_le_mul_left n hm
  omega
