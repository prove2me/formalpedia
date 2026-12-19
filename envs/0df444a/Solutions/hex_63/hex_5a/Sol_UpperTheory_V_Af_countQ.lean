-- Prove2me | solution 1 for UpperTheory.V.Af.countQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T02:08:02.997374+00:00
-- url     : https://prove2.me/submissions/824c536d-b64c-4e3b-8595-e97093e4b1d4

import Definitions.hex_25.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Hypotheses2
import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_43.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_SatR
import Definitions.hex_7b.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_QbarInst
import Definitions.hex_f2.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_LevelQ
import Definitions.hex_5e.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_IsoOfFrob
import Definitions.hex_da.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_CountQuadraticOfHyp
import Definitions.hex_0c.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_CountQ
import Theorems.hex_2a.hex_4b.Thm_UpperTheory_V_Br_count_quadratic_of_hypotheses


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.V.Af
theorem _root_.solution :
    UpperTheory.V.Af.Hypotheses₂ → UpperTheory.V.Af.CountQ := UpperTheory.V.Br.count_quadratic_of_hypotheses
end UpperTheory.V.Af
