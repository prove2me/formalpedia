-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm05_healing_weights_uniqueness_N_ge_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:00:58.655333+00:00
-- url     : https://prove2.me/submissions/d442583b-ce33-4b42-b3cf-99cd33c6488a

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (N g wd2 wp2 : Int)
    (hN : N ≥ 3) (hg : g > 0)
    (hCr : hInfCross4 N g wd2 wp2 = hInfRad4 N g)
    (hPp : hInfPerp4 N g wp2 = hInfRad4 N g) :
    wd2 = 1 ∧ wp2 = 1 := by
  unfold hInfCross4 hInfRad4 at hCr
  unfold hInfPerp4 hInfRad4 at hPp
  have h1 : 2 * (N - 1) * g * (wp2 - 1) = 0 := by grind
  have hpos : 2 * (N - 1) * g > 0 := Int.mul_pos (by omega) hg
  have hwp : wp2 = 1 := by
    rcases Int.mul_eq_zero.mp h1 with hzero | hzero
    · omega
    · omega
  subst hwp
  have h2 : g * (wd2 - 1) = 0 := by grind
  have hwd : wd2 = 1 := by
    rcases Int.mul_eq_zero.mp h2 with hzero | hzero
    · omega
    · omega
  exact ⟨hwd, rfl⟩
