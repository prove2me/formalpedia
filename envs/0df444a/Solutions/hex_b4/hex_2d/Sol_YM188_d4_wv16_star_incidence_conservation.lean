-- Prove2me | solution 1 for YM188.d4_wv16_star_incidence_conservation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T02:18:05.859265+00:00
-- url     : https://prove2.me/submissions/d5884222-ce4b-497e-99e6-18140be54ca3

theorem solution :
    (16 * 8 = 8 * 8 + 32 * 2) ∧
    ((4 + 4 * 7) + (4 + 4 * 7 + 4 * 14) = 8 + 112) ∧
    (4 * 1 + 4 * 3 = 16) := by decide
