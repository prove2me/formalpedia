-- Prove2me | solution 2 for CartanKillingClosureChevalleyRicci.horner_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:17:37.641425+00:00
-- url     : https://prove2.me/submissions/7ce5883f-3f6f-4916-84eb-5c3890c45cdf

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution {m a b : Int} (hm : 0 ≤ m) (ha : 0 < a) (hb : 0 < b) :
    0 < a * m + b := by
  have := Int.mul_nonneg (Int.le_of_lt ha) hm
  omega
