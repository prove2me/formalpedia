-- Prove2me | solution 1 for PI.WBL.NIS.normIdSm_of_growth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:43:04.288674+00:00
-- url     : https://prove2.me/submissions/18169b9a-a5e0-48aa-be0c-1c23ef48a0ca

import Definitions.hex_c8.hex_83.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_NormIdFix
import Definitions.hex_da.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_IsHaarOnUWsetOfIsHaarOnOfUnivEqOne
import Definitions.hex_03.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_NormIdFixM
import Theorems.hex_bf.hex_c4.Thm_PI_WBL_NIS_measSideP
import Theorems.hex_ea.hex_5e.Thm_PI_WBL_NIS_normIdSm_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.WBL PI.WBL.NIS
namespace PI.WBL.NIS
theorem _root_.solution (hGS : Formalism.FourierDecayAlt.ThreeDimData.GrowthS) (hGG : Formalism.FourierDecayAlt.ThreeDimData.GrowthG) : Formalism.FourierDecayAlt.ThreeDimData.NormIdSm :=
  normIdSm_of hGS hGG measSideP
end PI.WBL.NIS
