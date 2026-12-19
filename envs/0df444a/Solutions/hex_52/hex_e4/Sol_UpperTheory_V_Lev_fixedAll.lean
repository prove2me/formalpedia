-- Prove2me | solution 1 for UpperTheory.V.Lev.fixedAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T13:09:38.160787+00:00
-- url     : https://prove2.me/submissions/980b0376-8df8-49a0-87fc-849ff5896d8d

import Definitions.hex_58.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_FlagPol
import Definitions.hex_83.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_FixedDvd
import Definitions.hex_48.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_FixedUnr
import Definitions.hex_13.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_FixedSs
import Definitions.hex_30.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_FixedAll
import Theorems.hex_1b.hex_03.Thm_UpperTheory_V_Lev_fixedDvd
import Theorems.hex_9e.hex_4c.Thm_UpperTheory_V_Lev_fixedSs
import Theorems.hex_cc.hex_c4.Thm_UpperTheory_V_Lev_fixedUnr
import Theorems.hex_ee.hex_d0.Thm_UpperTheory_V_Lev_flagPol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.V.Lev
theorem _root_.solution (P : UpperTheory.V.Af.Hypotheses₂) : UpperTheory.V.Lev.FixedSs :=
  UpperTheory.V.Lev.fixedSs UpperTheory.V.Lev.flagPol (UpperTheory.V.Lev.fixedDvd P) (UpperTheory.V.Lev.fixedUnr P)
end UpperTheory.V.Lev
