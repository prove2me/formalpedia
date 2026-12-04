-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.highestUnipotentIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:36:03.346777+00:00
-- url     : https://prove2.me/submissions/452ea8f3-6669-459f-a117-e5f2e530b7ce

import Definitions.hex_bd.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VecVAppendSingletonEqVecVSliceAt
import Definitions.hex_c1.hex_36.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialHeadTypes
import Definitions.hex_cb.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopUnipotentIntegralRankZero
import Definitions.hex_73.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopUnipotentIntegralPositive
import Theorems.hex_5a.hex_ec.Thm_Formalism_FourierDecayAlt_P_PBM_top_unipotent_integral_positive
import Theorems.hex_9b.hex_a8.Thm_Formalism_FourierDecayAlt_P_CompactCoefficientAppend_top_unipotent_integral_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution : PBI.HighestUnipotentIntegral := by
  intro Wp Wq _ _ _ _ _ _ P p F h ζ hh ν'r m₀r hF hζ hν hm
  by_cases hR : P.r = 0
  · exact CompactCoefficientAppend.top_unipotent_integral_zero Wp Wq P p F h ζ hh ν'r m₀r hR hF hζ hν hm
  · exact top_unipotent_integral_positive Wp Wq P p F h ζ hh ν'r m₀r hF hζ hν hm (by omega)
end Formalism.FourierDecayAlt.P.PBM
