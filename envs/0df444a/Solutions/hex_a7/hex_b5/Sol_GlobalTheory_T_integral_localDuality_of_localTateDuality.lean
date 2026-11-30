-- Prove2me | solution 1 for GlobalTheory.T.integral_localDuality_of_localTateDuality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:11:13.855199+00:00
-- url     : https://prove2.me/submissions/ce86fab8-33b6-4c56-bec9-20a366a399f3

import Mathlib
import Definitions.hex_62.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralLocalDualityOfLocalTateDuality
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralLocalDualityOfLocalTateDualityStatement
import Theorems.hex_8f.hex_a7.Thm_GlobalTheory_LocDualInt_int_iso_of_localTateDuality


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
theorem _root_.solution : Formalism.GaloisCohomology.LocalTateDualityK → ReciprocityTheory.ChartRestriction.T2.IntIso := by
  first | exact @GlobalTheory.LocDualInt.int_iso_of_localTateDuality | exact GlobalTheory.LocDualInt.int_iso_of_localTateDuality | (intros; apply GlobalTheory.LocDualInt.int_iso_of_localTateDuality <;> assumption)
end _root_.GlobalTheory.T
