-- Prove2me | solution 2 for BohrBochnerOpticalBloch.thm19_zero_temp_rabi_catastrophe
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:41:32.698915+00:00
-- url     : https://prove2.me/submissions/3cfa30af-1d43-4d9a-be06-aeb66f2813c2

import Theorems.hex_95.hex_af.Thm_BohrBochnerOpticalBloch_sq_nonneg

open BohrBochnerOpticalBloch

theorem solution (gd gp Om k : Int)
    (hgd : 0 < gd) (hOm : Om ≠ 0) :
    (0 < gp -> 0 * (4 * gp * gp - 2 * k * gp) - (Om * gp) * (Om * gp) < 0) /\
    (gp = 0 -> 0 * (gd * gd - 2 * k * gd) - (Om * gd) * (Om * gd) < 0) := by
  constructor
  · intro hpos
    have hne : Om * gp ≠ 0 := by
      intro h0
      have := Int.mul_eq_zero.mp h0
      rcases this with hO | hg
      · exact hOm hO
      · omega
    have hsq : 0 <= (Om * gp) * (Om * gp) := sq_nonneg (Om * gp)
    have hpos_sq : 0 < (Om * gp) * (Om * gp) := by
      by_cases hz : (Om * gp) * (Om * gp) = 0
      · exfalso
        have := Int.mul_eq_zero.mp hz
        rcases this with h | h <;> exact hne h
      · omega
    omega
  · intro hzero
    have hne : Om * gd ≠ 0 := by
      intro h0
      have := Int.mul_eq_zero.mp h0
      rcases this with hO | hd
      · exact hOm hO
      · omega
    have hsq : 0 <= (Om * gd) * (Om * gd) := sq_nonneg (Om * gd)
    have hpos_sq : 0 < (Om * gd) * (Om * gd) := by
      by_cases hz : (Om * gd) * (Om * gd) = 0
      · exfalso
        have := Int.mul_eq_zero.mp hz
        rcases this with h | h <;> exact hne h
      · omega
    omega
