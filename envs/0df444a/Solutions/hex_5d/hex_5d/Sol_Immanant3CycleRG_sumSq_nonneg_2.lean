-- Prove2me | solution 2 for Immanant3CycleRG.sumSq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:00:24.086641+00:00
-- url     : https://prove2.me/submissions/ece3c499-1224-4c26-8c21-0724e7d606a8

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution (xs : List Int) : 0 ≤ sumSq xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    unfold sumSq
    have hx : 0 ≤ x * x := by
      cases x with
      | ofNat n =>
        exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
      | negSucc n =>
        have h1 : (Int.negSucc n) * (Int.negSucc n) = Int.ofNat ((n + 1) * (n + 1)) := by
          simp [Int.negSucc_mul_negSucc]
        rw [h1]
        exact Int.natCast_nonneg _
    omega
