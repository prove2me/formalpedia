-- Prove2me | solution 1 for BesselWronskianParity.global_ratio_gap_strict_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:01:47.384845+00:00
-- url     : https://prove2.me/submissions/a392d953-f588-4e0a-b7be-bdc2f0bf5e22

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem solution
    (m bn bd rn rd : Int)
    (hm : 1 ≤ m) (hbn : 0 < bn) (hbd : 0 < bd) (hrn : 0 < rn) (hrd : 0 < rd)
    (hamos : (2 * m + 1) * bd * rn * rd < bn * (rd * rd - rn * rn)) :
    let d_num := bn * (rd * rd - rn * rn) - (2 * m + 1) * bd * rn * rd
    let factor := bn * (rd * rd + rn * rn) - 3 * bd * rn * rd
    0 < d_num ∧ 0 < factor ∧ 0 < d_num * factor := by
  dsimp only
  have hd : 0 < bn * (rd * rd - rn * rn) - (2 * m + 1) * bd * rn * rd := by omega
  have hrn2 : 0 < rn * rn := Int.mul_pos hrn hrn
  have hbn_rn2 : 0 < bn * (rn * rn) := Int.mul_pos hbn hrn2
  have hbd_rn : 0 < bd * rn := Int.mul_pos hbd hrn
  have hbd_rn_rd : 0 < bd * rn * rd := Int.mul_pos hbd_rn hrd
  have hstep1 : 3 * bd * rn * rd ≤ (2 * m + 1) * bd * rn * rd := by
    have hcoeff : 3 ≤ 2 * m + 1 := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hcoeff (Int.le_of_lt hbd_rn_rd)
    simpa [Int.mul_assoc] using hmul
  have hstep2 : bn * (rd * rd - rn * rn) < bn * (rd * rd + rn * rn) := by
    have hdiff : bn * (rd * rd + rn * rn) - bn * (rd * rd - rn * rn) = 2 * (bn * (rn * rn)) := by
      grind
    omega
  have hfac : 0 < bn * (rd * rd + rn * rn) - 3 * bd * rn * rd := by omega
  exact ⟨hd, hfac, Int.mul_pos hd hfac⟩
