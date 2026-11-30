-- Prove2me | solution 1 for Formalism.LIFT.lift_LagrangeIdealInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:19:16.270782+00:00
-- url     : https://prove2.me/submissions/9902f68f-2e6d-444f-8c8c-ee17b858ef06

import Definitions.hex_35.hex_55.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_LagrangeIdeal
import Definitions.hex_14.hex_f9.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_LagrangeIdealCyc
import Definitions.hex_a7.hex_8b.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_Graded
import Definitions.hex_23.hex_18.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_CompsOfMemMap
import Definitions.hex_c9.hex_bc.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_UClaim
import Definitions.hex_8c.hex_f3.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_UChase
import Definitions.hex_b5.hex_68.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_CoeffSumXPowMulExpand
import Definitions.hex_88.hex_54.Def_Formalism_LagrangeIdealLifts_LiftLagrangeIdealInt
import Theorems.hex_e4.hex_af.Thm_Formalism_LIFT_lagrangian_ideal_integral_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.LIFT
namespace Formalism.LIFT
theorem _root_.solution : LagrangeIdealInt := lagrangian_ideal_integral_holds
end Formalism.LIFT
