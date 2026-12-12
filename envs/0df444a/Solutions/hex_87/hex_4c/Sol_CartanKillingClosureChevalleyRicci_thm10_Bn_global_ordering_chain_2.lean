-- Prove2me | solution 2 for CartanKillingClosureChevalleyRicci.thm10_Bn_global_ordering_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:08:24.397519+00:00
-- url     : https://prove2.me/submissions/4ccc0b5a-ed8a-4f21-af47-cbee9ca27373

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (n : Int) (hn : 3 ≤ n) :
    10 * n - 17 > 2 * (n - 2) := by
  omega
