-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm06_cptp_cone_obstruction_no_perp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:01:10.139352+00:00
-- url     : https://prove2.me/submissions/a3aab536-b3e6-415f-908d-d84a062c8650

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (N g : Int) (hN : N ≥ 3) (hg : g > 0) :
    hInfRad4 N g - hInfPerp4 N g 0 = 2 * (N - 1) * g ∧ hInfRad4 N g > hInfPerp4 N g 0 := by
  unfold hInfRad4 hInfPerp4
  have hdiff : 2 * N * g - (2 * g + 2 * (N - 1) * g * 0) = 2 * (N - 1) * g := by grind
  have hpos : 2 * (N - 1) * g > 0 := Int.mul_pos (by omega) hg
  exact ⟨hdiff, by omega⟩
