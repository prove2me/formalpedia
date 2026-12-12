-- Prove2me | solution 2 for CartanKillingClosureChevalleyRicci.thm04_Cn_C2_short_gt_long
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:19:54.367024+00:00
-- url     : https://prove2.me/submissions/02b98a0a-836c-42f7-9cc1-1530ffe6b8a3

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution :
    (13 : Int) * 13 > 9 * 17 ∧
    (48 : Int) * (-1) * (-1) - 100 * (-1) * 12 + 39 * 12 * 12 > 0 ∧
    (100 : Int) > 0 ∧ (39 : Int) > 0 := by
  decide
