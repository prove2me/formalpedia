-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.lemma_one_eight_of_different
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:09:55.192383+00:00
-- url     : https://prove2.me/submissions/f6d8826f-2858-432f-8b1b-34974401072e

import Mathlib
import Definitions.hex_26.hex_b2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PointsPropertyOfD7
import Definitions.hex_39.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneEightOfPolarisation
import Definitions.hex_48.hex_61.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneEightOfDifferent
import Theorems.hex_8d.hex_6c.Thm_Formalism_MainNotions_UnusedSlot33_PolarisationData_pol
import Theorems.hex_09.hex_74.Thm_Formalism_MainNotions_UnusedSlot33_lemma_one_eight_of_polarisation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition Ideal
open scoped Pointwise
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices Formalism.FrobeniusOrbits.OrdUnimod
namespace Formalism.MainNotions.UnusedSlot33
theorem _root_.solution (D : D7) (hA : DiffK D) (hB : NormK D) : Conclusion8 D := by
  exact lemma_one_eight_of_polarisation D (PolarisationData.pol D hA hB)
end Formalism.MainNotions.UnusedSlot33
