-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm18_n3_landau_sextic_strict_positivity_at_critical
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:04:30.721045+00:00
-- url     : https://prove2.me/submissions/fa1e641c-3ca0-4706-b09d-9079e2a1033e

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution :
    let c : Int := -4
    let num9 : Int := -(35 * c * c * c * 1 + 5 * c * c * c * 9
      + 60 * c * c * 1 - 60 * c * c * 9
      + 270 * c * 1 - 270 * c * 9
      + 288 * 1 - 288 * 9)
    num9 = 6464 ∧ 6464 * 5 = 40 * 808 := by
  decide
