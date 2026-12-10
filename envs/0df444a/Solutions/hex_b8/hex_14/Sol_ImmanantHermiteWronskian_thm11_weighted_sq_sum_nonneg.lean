-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm11_weighted_sq_sum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:34:51.169021+00:00
-- url     : https://prove2.me/submissions/ccbf1ca8-873d-419a-bb7c-445a0110ae4f

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG
import Theorems.hex_9a.hex_5c.Thm_ImmanantHermiteWronskian_int_sq_nonneg

open ImmanantHermiteWronskian

theorem solution (xs : List (Nat × Int)) :
    0 ≤ weightedSqSum xs := by
  induction xs with
  | nil =>
    dsimp [weightedSqSum]
    omega
  | cons hd tl ih =>
    rcases hd with ⟨m, x⟩
    dsimp [weightedSqSum]
    have h1 : 0 ≤ (m : Int) * (x * x) :=
      Int.mul_nonneg (Int.natCast_nonneg m) (int_sq_nonneg x)
    omega
