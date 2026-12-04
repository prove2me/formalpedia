-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.TNM.HM.aC_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:20:15.669128+00:00
-- url     : https://prove2.me/submissions/28865bc4-c992-41b2-8741-c9697343eba4

import Definitions.hex_aa.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeas
import Definitions.hex_95.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_a9.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasHM
import Theorems.hex_1a.hex_16.Thm_Formalism_FourierDecayAlt_P_CutBP_TNM_HM_herm_cont
import Theorems.hex_07.hex_e9.Thm_Formalism_FourierDecayAlt_P_CutBP_TNM_HM_pW_cont
import Theorems.hex_a1.hex_8b.Thm_Formalism_FourierDecayAlt_P_B2x7_herm_cont
import Theorems.hex_d7.hex_cb.Thm_Formalism_FourierDecayAlt_P_B2x9_herm_cont
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_3b.hex_27.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.TNM Formalism.FourierDecayAlt.P.CutBP.TNM.HM
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Matrix
open Formalism.FourierDecayAlt.P5.HerB
noncomputable section
variable {k r : ℕ}
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutBP.TNM.HM
theorem _root_.solution (z e : Fin (2 * r + k + 1) → ℂ) : Continuous (aC k r z e) := by
  have hp := pW_cont (k := k) (r := r) z
  unfold aC
  exact (herm_cont (k := k) (r := r)).comp (hp.prodMk continuous_const)
end Formalism.FourierDecayAlt.P.CutBP.TNM.HM
