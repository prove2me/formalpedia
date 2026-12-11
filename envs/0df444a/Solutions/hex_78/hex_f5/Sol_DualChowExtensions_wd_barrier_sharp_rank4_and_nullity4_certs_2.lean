-- Prove2me | solution 2 for DualChowExtensions.wd_barrier_sharp_rank4_and_nullity4_certs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:18:10.932065+00:00
-- url     : https://prove2.me/submissions/ef7b7c90-47bb-4c72-96aa-6b65f686c4bf

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution :
    -- (1) r = 4, h = 11, j = 0, λ_h = 19/20: 28/275 * 7/15 - 17/55 * 26/165 = -18/15125
    (28 : Int) * 7 * (55 * 165) - 17 * 26 * (275 * 15) = -18 * (275 * 15 * 55 * 165 / 15125)
    ∧ (28 : Int) * 7 * (55 * 165) < 17 * 26 * (275 * 15)
    -- (2) r = 8, h = 11 (nullity 4), j = 0, λ_h = 3/4: 59/110 * 14/5 - 8/11 * 114/55 = -17/3025
    ∧ (59 : Int) * 14 * (11 * 55) - 8 * 114 * (110 * 5) = -17 * (110 * 5 * 11 * 55 / 3025)
    ∧ (59 : Int) * 14 * (11 * 55) < 8 * 114 * (110 * 5) := by
  decide
