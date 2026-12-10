-- Prove2me | solution 1 for CurvedGaugeTricklingDown.curved_strictly_breaks_half_barrier
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:07:19.244995+00:00
-- url     : https://prove2.me/submissions/ec6a2ac0-ae58-4885-8ad2-811ed435c34a

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem solution (D k m r : Int)
    (hk : k > 0) (hm_pos : m > 0) (hr_nonneg : r ≥ 0)
    (hr : r * r = (D - 2 * m) * (D - 2 * m) + 4 * m * k) :
    D + r > 2 * m := by
  if hgt : D + r > 2 * m then
    exact hgt
  else
    have hdiff : (2 * m - D) * (2 * m - D) - r * r = (2 * m - D - r) * (2 * m - D + r) := by
      have h1 : (2 * m - D - r) * (2 * m - D + r) = (2 * m - D) * (2 * m - D) - r * r := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm r (2 * m - D)]; omega
      omega
    have hnonneg : (2 * m - D - r) * (2 * m - D + r) ≥ 0 :=
      Int.mul_nonneg (by omega) (by omega)
    have hmk : m * k > 0 := Int.mul_pos hm_pos hk
    have h4mk : 4 * m * k = 4 * (m * k) := Int.mul_assoc 4 m k
    have hsq2 : (D - 2 * m) * (D - 2 * m) = (2 * m - D) * (2 * m - D) := by
      have : D - 2 * m = -(2 * m - D) := by omega
      rw [this, Int.neg_mul_neg]
    rw [hsq2, h4mk] at hr
    omega
