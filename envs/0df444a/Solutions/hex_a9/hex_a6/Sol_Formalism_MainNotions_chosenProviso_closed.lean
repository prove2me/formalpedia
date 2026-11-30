-- Prove2me | solution 1 for Formalism.MainNotions.chosenProviso_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:50:35.308965+00:00
-- url     : https://prove2.me/submissions/91fb2b96-2e1d-4ac8-91d7-fb0a86990bf6

import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Theorems.hex_25.hex_05.Thm_Formalism_MainNotions_Closed_of_all
import Theorems.hex_55.hex_6b.Thm_Formalism_MainNotions_chosenProviso_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions
namespace Formalism.MainNotions
theorem _root_.solution (𝒞 : FamClass) (C3 C0 : ℝ) (hC0 : Real.exp 1 ≤ C0) :
    Closed 𝒞 (fun Fm _ => StandardLattice.FamilyPartFour Fm C3 → LinkB.RankHypF Fm → ChosenProviso Fm C0) :=
  Closed.of_all fun Fm _ h4 hR => chosenProviso_sup Fm C3 C0 hC0 h4 hR
end Formalism.MainNotions
