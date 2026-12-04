-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.top_truncation_of_averages
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:35:46.001936+00:00
-- url     : https://prove2.me/submissions/e3269cee-a180-40c6-bfab-8ac44986f9bf

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_36.hex_9d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpNormPiLe
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_ae.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartCoefficientHasCompactSupport
import Definitions.hex_06.hex_9d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkCpt
import Definitions.hex_c7.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMK2
import Definitions.hex_42.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTopKr
import Definitions.hex_2e.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMKTop
import Definitions.hex_da.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTop
import Theorems.hex_da.hex_3b.Thm_Formalism_FourierDecayAlt_P_CutEX_MkTopPf_right_average_formula
import Theorems.hex_37.hex_d3.Thm_Formalism_FourierDecayAlt_P_CutEX_MkTopPf_left_average_formula
import Theorems.hex_31.hex_05.Thm_Formalism_FourierDecayAlt_P_CutMK_mkTop_of_avgs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : CutEX.MkTop :=
  CutMK.mkTop_of_avgs CutEX.MkTopPf.right_average_formula CutEX.MkTopPf.left_average_formula
end Formalism.FourierDecayAlt.P
