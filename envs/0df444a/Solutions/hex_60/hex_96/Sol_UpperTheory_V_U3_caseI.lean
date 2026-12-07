-- Prove2me | solution 1 for UpperTheory.V.U3.caseI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:20:32.049244+00:00
-- url     : https://prove2.me/submissions/c8a9fc6d-626b-4719-9c50-1a1854bd705c

import Definitions.hex_2b.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_OneCharOf
import Definitions.hex_be.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_OrbEquiv
import Definitions.hex_67.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_CorGSumLog
import Definitions.hex_17.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_CountI
import Definitions.hex_ec.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_CorGKOf
import Theorems.hex_8a.hex_0b.Thm_UpperTheory_V_U3_corGK_of
import Theorems.hex_12.hex_f1.Thm_UpperTheory_V_U3_countI


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.U3
namespace UpperTheory.V.U3
theorem _root_.solution (h : Inp) (ha : Aut.AutomorphyUnramifiedCoefficients) : HV.CountI := countI (corGK_of h ha)
end UpperTheory.V.U3
