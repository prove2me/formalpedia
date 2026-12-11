-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm20_n3_critical_constant_lambda3_relation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:04:53.504632+00:00
-- url     : https://prove2.me/submissions/956d2788-1eaf-4ec4-8e95-20d02810351a

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (e q : Int) :
    (8 * e ≥ q - e ↔ 9 * e ≥ q) ∧ (8 * e < q - e ↔ 9 * e < q) := by
  omega
