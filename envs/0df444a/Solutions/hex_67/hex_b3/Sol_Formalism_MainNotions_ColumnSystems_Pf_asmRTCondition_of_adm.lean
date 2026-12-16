-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.asmRTCondition_of_adm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:58:25.995621+00:00
-- url     : https://prove2.me/submissions/9b40fd33-cd2f-4f9c-9513-4acfb22a93ad

import Definitions.hex_9c.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity
import Definitions.hex_d2.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestAssumptionsOfThreeInterfaces
import Definitions.hex_c3.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestTCore
import Definitions.hex_d2.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColTop
import Definitions.hex_74.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColumnPolynomialCovectorZero
import Definitions.hex_d9.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials
import Theorems.hex_b4.hex_c5.Thm_Formalism_MainNotions_ColumnSystems_Pf_restCols
import Theorems.hex_35.hex_9c.Thm_Formalism_MainNotions_ColumnSystems_Pf_restPre
import Theorems.hex_91.hex_d8.Thm_Formalism_MainNotions_ColumnSystems_Pf_restTCore
import Theorems.hex_1e.hex_f3.Thm_Formalism_MainNotions_ColumnSystems_Pf_rest_assumptions_of_three_interfaces


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {D : Formalism.BasicNotions.D7} (hA : admitted D) : RestAsmRT := rest_assumptions_of_three_interfaces hA restCols restPre restTCore
end Formalism.MainNotions.ColumnSystems.Pf
