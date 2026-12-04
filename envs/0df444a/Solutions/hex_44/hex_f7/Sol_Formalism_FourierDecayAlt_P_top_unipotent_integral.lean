-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.top_unipotent_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:07:59.823928+00:00
-- url     : https://prove2.me/submissions/ec78063a-c4e9-4177-ae59-98da70ca5fe6

import Definitions.hex_bd.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VecVAppendSingletonEqVecVSliceAt
import Definitions.hex_c1.hex_36.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialHeadTypes
import Definitions.hex_cb.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopUnipotentIntegralRankZero
import Definitions.hex_73.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopUnipotentIntegralPositive
import Theorems.hex_b5.hex_fc.Thm_Formalism_FourierDecayAlt_P_PBM_highestUnipotentIntegral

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : PBI.HighestUnipotentIntegral := PBM.highestUnipotentIntegral
end Formalism.FourierDecayAlt.P
