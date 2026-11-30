-- Prove2me | solution 1 for GlobalTheory.T.local_cohomology_seven_elementary_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:57:20.611569+00:00
-- url     : https://prove2.me/submissions/83cd2173-1edd-4d51-afca-7c561d2b3952

import Mathlib
import Definitions.hex_d2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCohomologySevenElementaryFacts
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_f3.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCohomologySevenElementaryFactsStatement
import Theorems.hex_d9.hex_20.Thm_GlobalTheory_LocElem_elem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ReciprocityTheory.ChartRestriction.T2.Elem := by
  first | exact @GlobalTheory.LocElem.elem | exact GlobalTheory.LocElem.elem | (intros; apply GlobalTheory.LocElem.elem <;> assumption)
end _root_.GlobalTheory.T
