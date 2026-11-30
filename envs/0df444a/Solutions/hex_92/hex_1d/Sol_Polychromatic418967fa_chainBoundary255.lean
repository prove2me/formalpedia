-- Prove2me | solution 1 for Polychromatic418967fa.chainBoundary255
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T21:20:34.866578+00:00
-- url     : https://prove2.me/submissions/66cb1ea4-f6ee-40f6-ae27-f8899db83243

import Definitions.hex_a2.hex_2c.Def_Polychromatic418967fa_Branch243
import Definitions.hex_25.hex_af.Def_Polychromatic418967fa_Branch244
import Definitions.hex_e0.hex_fb.Def_Polychromatic418967fa_Branch245
import Definitions.hex_1e.hex_19.Def_Polychromatic418967fa_Branch246
import Definitions.hex_82.hex_f2.Def_Polychromatic418967fa_Branch247
import Definitions.hex_20.hex_36.Def_Polychromatic418967fa_Branch248
import Definitions.hex_a6.hex_82.Def_Polychromatic418967fa_Branch249
import Definitions.hex_35.hex_d7.Def_Polychromatic418967fa_Branch250
import Definitions.hex_00.hex_5f.Def_Polychromatic418967fa_Branch251
import Definitions.hex_db.hex_33.Def_Polychromatic418967fa_Branch252
import Definitions.hex_65.hex_a3.Def_Polychromatic418967fa_Branch253
import Definitions.hex_74.hex_e4.Def_Polychromatic418967fa_Branch254
import Theorems.hex_c0.hex_26.Thm_Polychromatic418967fa_chainBoundary243
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution : allC 255 :=
(allC_succ 254 Polychromatic418967fa.branch_254 (allC_succ 253 Polychromatic418967fa.branch_253 (allC_succ 252 Polychromatic418967fa.branch_252 (allC_succ 251 Polychromatic418967fa.branch_251 (allC_succ 250 Polychromatic418967fa.branch_250 (allC_succ 249 Polychromatic418967fa.branch_249 (allC_succ 248 Polychromatic418967fa.branch_248 (allC_succ 247 Polychromatic418967fa.branch_247 (allC_succ 246 Polychromatic418967fa.branch_246 (allC_succ 245 Polychromatic418967fa.branch_245 (allC_succ 244 Polychromatic418967fa.branch_244 (allC_succ 243 Polychromatic418967fa.branch_243 Polychromatic418967fa.chainBoundary243))))))))))))
