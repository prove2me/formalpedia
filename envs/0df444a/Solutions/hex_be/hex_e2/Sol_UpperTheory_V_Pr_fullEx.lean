-- Prove2me | solution 1 for UpperTheory.V.Pr.fullEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:21:04.405125+00:00
-- url     : https://prove2.me/submissions/0d8752dd-f5ab-4537-b2d4-eaf441650dfd

import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_a7.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ExpSums
import Definitions.hex_43.hex_f3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrreducibleCoverForms
import Definitions.hex_25.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FullEx
import Theorems.hex_7b.hex_3c.Thm_UpperTheory_Reformulated_B_StronglyIrreducibleFreeRatios_fullEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open Matrix
namespace UpperTheory.V.Pr
theorem _root_.solution :
    UpperTheory.V.Pr.FullEx :=
  _root_.UpperTheory.Reformulated.B.StronglyIrreducibleFreeRatios.fullEx
end UpperTheory.V.Pr
