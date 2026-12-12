-- Prove2me | solution 2 for CartanKillingClosureChevalleyRicci.thm19_F4_ray_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:10:38.077246+00:00
-- url     : https://prove2.me/submissions/967c6faf-13bf-4dd6-bd6c-29e75173edc6

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (t : Int) :
    let lam := 1 + 3 * t
    34980 * lam ^ 4 - 47625 * lam ^ 3 + 27470 * lam ^ 2 - 217469 * lam - 624428 =
    2833380 * t ^ 4 + 2491965 * t ^ 3 + 850275 * t ^ 2 - 496452 * t - 827072 := by
  intro lam
  grind
