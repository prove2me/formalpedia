-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.thm04_Cn_C2_short_gt_long
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:05:06.438128+00:00
-- url     : https://prove2.me/submissions/d5c18a6a-970c-4990-afac-6cf419215cd7

theorem solution :
    (13 : Int) * 13 > 9 * 17 ∧
    (48 : Int) * (-1) * (-1) - 100 * (-1) * 12 + 39 * 12 * 12 > 0 ∧
    (100 : Int) > 0 ∧ (39 : Int) > 0 := by decide
