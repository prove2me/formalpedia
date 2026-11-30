-- Prove2me | solution 1 for Formalism.NOK.nok_gauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:54:42.408981+00:00
-- url     : https://prove2.me/submissions/f3779b1b-a6c2-4728-91fa-5ddf29f07f9a

import Definitions.hex_ac.hex_84.Def_Formalism_GaussValuationBounds_GaussValueContraction_ExponentSumIdentity
import Definitions.hex_14.hex_78.Def_Formalism_GaussValuationBounds_GaussValueContraction_WStepContract
import Definitions.hex_39.hex_ff.Def_Formalism_GaussValuationBounds_GaussValueContraction_SigBound
import Definitions.hex_89.hex_17.Def_Formalism_GaussValuationBounds_GaussValueContraction_TruncationExponentBounds
import Definitions.hex_5a.hex_d5.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussValueContractionProofFactVariant
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Definitions.hex_7a.hex_7e.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussValueContractionProofFactBis
import Definitions.hex_06.hex_79.Def_Formalism_GaussValuationBounds_GaussValueContraction_KapBoundProof
import Definitions.hex_b4.hex_ad.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussMul
import Definitions.hex_13.hex_18.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussBasic
import Definitions.hex_08.hex_bb.Def_Formalism_GaussValuationBounds_GaussValueContraction_LemmaCVal
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Theorems.hex_f3.hex_79.Thm_Formalism_NOK_gaussEis_true
import Theorems.hex_fc.hex_e3.Thm_Formalism_NOK_gaussValC
import Theorems.hex_75.hex_b1.Thm_Formalism_NOK_gaussValMul
import Theorems.hex_74.hex_68.Thm_Formalism_NOK_gaussValUnit
import Theorems.hex_65.hex_22.Thm_Formalism_NOK_minLeGaussValAdd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK
namespace Formalism.NOK
theorem _root_.solution : GaussMul ∧ GaussAdd ∧ GaussC ∧ GaussUnit ∧ GaussEis :=
  ⟨gaussValMul, minLeGaussValAdd, gaussValC, gaussValUnit, gaussEis_true⟩
end Formalism.NOK
