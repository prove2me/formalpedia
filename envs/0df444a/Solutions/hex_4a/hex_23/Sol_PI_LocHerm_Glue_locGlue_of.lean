-- Prove2me | solution 1 for PI.LocHerm.Glue.locGlue_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:10:00.399263+00:00
-- url     : https://prove2.me/submissions/41a7015b-b578-401e-93a4-a2da170376ae

import Definitions.hex_22.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_MemOfProjEqZero
import Definitions.hex_57.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_RieszRepresentationHolds
import Definitions.hex_f7.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_ExistsIntegralMultiple
import Definitions.hex_76.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_LocGlueOf
import Theorems.hex_6c.hex_24.Thm_PI_LocHerm_Glue_existsIntegralMultiple
import Theorems.hex_75.hex_fa.Thm_PI_LocHerm_Glue_locGlue_of_pair
import Theorems.hex_09.hex_f2.Thm_PI_LocHerm_Glue_pair_of
import Theorems.hex_25.hex_3f.Thm_PI_LocHerm_Glue_rieszRepresentation_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.LocHerm PI.LocHerm.Glue
namespace PI.LocHerm.Glue
theorem _root_.solution (hO : PI.LocHerm.LocOProj) : PI.LocHerm.LocGlue :=
  locGlue_of_pair (pair_of rieszRepresentation_holds existsIntegralMultiple hO)
end PI.LocHerm.Glue
