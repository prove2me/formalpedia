-- Prove2me | solution 1 for UpperTheory.Gal.UnramifiedFromSplittingCriterion.unrField_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T03:25:57.419475+00:00
-- url     : https://prove2.me/submissions/4fe76489-3054-4d58-b224-12493bf53136

import Definitions.hex_4b.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_MainUnr
import Definitions.hex_8f.hex_80.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CharpolyFromTrace_UnlinkedOfType
import Definitions.hex_34.hex_11.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_UnrField
import Theorems.hex_79.hex_56.Thm_UpperTheory_Gal_UnramifiedFromSplittingCriterion_unrSplit_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Gal.UnramifiedFromSplittingCriterion
theorem _root_.solution : UpperTheory.Gal.NearKilling.UnrField := UpperTheory.Gal.UnramifiedFromSplittingCriterion.unrSplit_holds
end UpperTheory.Gal.UnramifiedFromSplittingCriterion
