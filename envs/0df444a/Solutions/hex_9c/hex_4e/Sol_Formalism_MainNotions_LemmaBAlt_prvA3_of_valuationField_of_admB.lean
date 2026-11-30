-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.prvA3_of_valuationField_of_admB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:19:43.221272+00:00
-- url     : https://prove2.me/submissions/007a31f7-076b-479a-b0c5-962693daf088

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_fc.hex_41.Thm_Formalism_MainNotions_LemmaBAlt_lemma_A3_of_word_bound
import Theorems.hex_85.hex_f5.Thm_Formalism_MainNotions_LemmaBAlt_word_valuation_bounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hV : ValuationLemmaField D) (hB : AdmB D) : DefiniteRankOne D := lemma_A3_of_word_bound D word_valuation_bounds hV hB
end Formalism.MainNotions.LemmaBAlt
