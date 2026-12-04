-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.list_duality_level_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:07:04.876076+00:00
-- url     : https://prove2.me/submissions/4e2ab6b7-46a8-43a5-9350-15fdf4dbbae4

import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Definitions.hex_01.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PictureMemLevelZeroClass
import Definitions.hex_00.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormZeroEqSlotPairingOfLe
import Theorems.hex_75.hex_dc.Thm_Formalism_FourierDecayAlt_P_PBF_pb_sizeStd_main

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
theorem _root_.solution : Formalism.FourierDecayAlt.KB.SizeStd := PBF.pb_sizeStd_main
end Formalism.FourierDecayAlt.P
