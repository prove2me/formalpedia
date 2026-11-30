-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.omNormCofactorOfParts_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:29:07.38105+00:00
-- url     : https://prove2.me/submissions/d1cafa1f-0949-42f7-b112-3a3f10a02154

import Definitions.hex_66.hex_cd.Def_Formalism_HermitianCurvature_LetterProductDoubleDegreeCount
import Definitions.hex_2e.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmegaNormCofactorOfParts
import Theorems.hex_36.hex_7c.Thm_Formalism_FourierDecayAlt_P_omNormCofactor_statement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Matrix
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : C7.OmNormCofactorOfParts := fun _ _ => omNormCofactor_statement
end Formalism.FourierDecayAlt.P
