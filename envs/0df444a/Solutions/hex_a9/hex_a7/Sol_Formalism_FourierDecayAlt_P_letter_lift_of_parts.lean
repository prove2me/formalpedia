-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.letter_lift_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:21:08.648999+00:00
-- url     : https://prove2.me/submissions/f36ac21f-f632-4902-a146-4e970c806257

import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_36.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LetterLiftOfParts
import Theorems.hex_ea.hex_de.Thm_Formalism_FourierDecayAlt_P_TLA_ColumnLift_letter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.TL.LetterLiftOfParts := by
  intro hB hLS hMS A S _ _ _ _ _ _ r n L st Lf l w h hS hn hA i e e'
  exact TLA.ColumnLift.letter hB hLS hMS h hS hn l w hA i e e'
end Formalism.FourierDecayAlt.P
