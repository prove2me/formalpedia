-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.pb_headTop_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:10:13.631478+00:00
-- url     : https://prove2.me/submissions/1e00c97f-c5b8-4dcb-9d9e-d257fbadc183

import Definitions.hex_d1.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadTopOfRadialExhaustion
import Definitions.hex_be.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadWeightAt
import Definitions.hex_df.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbHeadTopOf
import Theorems.hex_b6.hex_b4.Thm_Formalism_FourierDecayAlt_P_head_top_of_radial_exhaustion
import Theorems.hex_0b.hex_18.Thm_Formalism_FourierDecayAlt_P_head_weight_at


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
theorem _root_.solution (hU5 : PBI.HighestUnipotentIntegral) (hPic : PBI.ExhPic) : KB.HeadTop :=
  head_top_of_radial_exhaustion hU5 hPic head_weight_at
end Formalism.FourierDecayAlt.P
