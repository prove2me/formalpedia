-- Prove2me | solution 1 for CurvedGaugeTricklingDown.curved_master_root_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:07:07.773687+00:00
-- url     : https://prove2.me/submissions/53d5d8eb-2c9b-427c-90d4-5dba4c036adc

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem solution (D k m r : Int)
    (hr : r * r = (D - 2 * m) * (D - 2 * m) + 4 * m * k) :
    4 * m * (k + m - D) + 2 * D * (D + r) - (D + r) * (D + r) = 0 := by
  have hsq : (D + r) * (D + r) = D * D + 2 * D * r + r * r := by grind
  have hsq2 : (D - 2 * m) * (D - 2 * m) = D * D - 4 * D * m + 4 * m * m := by grind
  rw [hsq, hr, hsq2]
  grind
