-- Prove2me | solution 1 for UpperTheory.V.U3.corGK_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:56:05.729334+00:00
-- url     : https://prove2.me/submissions/10302854-a435-43ff-a668-4f7e69db2548

import Definitions.hex_2b.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_OneCharOf
import Definitions.hex_be.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_OrbEquiv
import Definitions.hex_67.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_CorGSumLog
import Definitions.hex_17.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_CountI
import Definitions.hex_ec.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_CorGKOf
import Theorems.hex_c1.hex_61.Thm_UpperTheory_V_U3_corGK
import Theorems.hex_e9.hex_23.Thm_UpperTheory_V_U3_oneChar
import Theorems.hex_7d.hex_d4.Thm_UpperTheory_V_U3_propGK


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
theorem _root_.solution (h : Inp) (ha : Aut.AutomorphyUnramifiedCoefficients) : CorGK := corGK (propGK h.number (oneChar h ha))
end UpperTheory.V.U3
