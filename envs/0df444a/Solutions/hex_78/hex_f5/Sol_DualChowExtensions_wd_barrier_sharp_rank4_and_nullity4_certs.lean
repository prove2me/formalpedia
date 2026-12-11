-- Prove2me | solution 1 for DualChowExtensions.wd_barrier_sharp_rank4_and_nullity4_certs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:16:39.802858+00:00
-- url     : https://prove2.me/submissions/46339e12-f415-45c6-b639-f44071b50224

import Mathlib
import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution :
    (28 : Int) * 7 * (55 * 165) - 17 * 26 * (275 * 15) = -18 * (275 * 15 * 55 * 165 / 15125)
    ∧ (28 : Int) * 7 * (55 * 165) < 17 * 26 * (275 * 15)
    ∧ (59 : Int) * 14 * (11 * 55) - 8 * 114 * (110 * 5) = -17 * (110 * 5 * 11 * 55 / 3025)
    ∧ (59 : Int) * 14 * (11 * 55) < 8 * 114 * (110 * 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
