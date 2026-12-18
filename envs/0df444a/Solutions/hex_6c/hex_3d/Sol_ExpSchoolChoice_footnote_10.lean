-- Prove2me | solution 1 for ExpSchoolChoice.footnote_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:36:03.284864+00:00
-- url     : https://prove2.me/submissions/71827352-04c7-449c-b4a4-f951dce1cd62

import Definitions.hex_2e.hex_0f.Def_ExpSchoolChoice_Mechanisms
import Definitions.hex_3a.hex_e0.Def_ExpSchoolChoice_Instances
open ExpSchoolChoice
set_option maxRecDepth 8192
theorem solution :
    eada marketCap (Function.update marketPref 6 footnote10Report) marketPri 6 = some 0 ∧
    rk (marketPref 6) 0 = 2 ∧
    eada marketCap marketPref marketPri 6 = some 2 ∧
    rk (marketPref 6) 2 = 3 := by decide +kernel
