-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.vector_isomorphism_compact_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:41:41.739+00:00
-- url     : https://prove2.me/submissions/c45269b6-f44c-4e25-8dc0-969b5e8de994

import Definitions.hex_f0.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UInvZeroAt
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_06.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorIsomorphismCompactSupport
import Theorems.hex_fc.hex_69.Thm_Formalism_FourierDecayAlt_P_PBFV_vIsoCpt_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.KB.VIsoCpt := Formalism.FourierDecayAlt.P.PBFV.vIsoCpt_main
end Formalism.FourierDecayAlt.P
