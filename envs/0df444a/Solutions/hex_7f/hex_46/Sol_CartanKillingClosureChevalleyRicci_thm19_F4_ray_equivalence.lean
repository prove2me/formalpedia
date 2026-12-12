-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.thm19_F4_ray_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:08:36.639331+00:00
-- url     : https://prove2.me/submissions/8b215c2d-bcc8-4d55-877a-bc3a8679f9e3

import Mathlib
import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (t : Int) :
    let lam := 1 + 3 * t
    34980 * lam ^ 4 - 47625 * lam ^ 3 + 27470 * lam ^ 2 - 217469 * lam - 624428 =
    2833380 * t ^ 4 + 2491965 * t ^ 3 + 850275 * t ^ 2 - 496452 * t - 827072 := by
  intro lam
  simp only [lam]
  ring
