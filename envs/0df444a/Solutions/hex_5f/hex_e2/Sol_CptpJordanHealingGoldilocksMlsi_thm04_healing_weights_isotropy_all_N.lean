-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm04_healing_weights_isotropy_all_N
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:00:41.773652+00:00
-- url     : https://prove2.me/submissions/efdf95e7-0f93-4b49-b7fc-071bb0772e91

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (N g : Int) :
    hInfCross4 N g 1 1 = hInfRad4 N g ∧ hInfPerp4 N g 1 = hInfRad4 N g := by
  unfold hInfRad4 hInfCross4 hInfPerp4
  grind
