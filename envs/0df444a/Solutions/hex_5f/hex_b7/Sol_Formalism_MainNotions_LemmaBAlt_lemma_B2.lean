-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.lemma_B2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:37:27.771581+00:00
-- url     : https://prove2.me/submissions/7f4b0ad9-72ea-4edc-a21e-eceeb72d883c

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Theorems.hex_66.hex_6d.Thm_Formalism_MainNotions_LemmaBAlt_B2_kcol_low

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) : PathWeightComponents D :=
  fun _ _ O _ _ _ _ _ _ _ _ _ LL B om hNK hom hpos P c J => B2.kcol_low O LL B om hNK hom hpos P c J
end Formalism.MainNotions.LemmaBAlt
