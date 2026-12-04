-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.TNM.HM.herm_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:58:11.284091+00:00
-- url     : https://prove2.me/submissions/b283c014-cd50-440d-ae69-20a45a47d152

import Definitions.hex_aa.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeas
import Definitions.hex_95.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_a9.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasHM
import Theorems.hex_32.hex_13.Thm_Formalism_FourierDecayAlt_P5_HerB_hb_self_real
import Theorems.hex_3c.hex_b1.Thm_Formalism_FourierDecayAlt_P5_HerB_hpk_herm
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_83.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx3_hpk_herm
import Theorems.hex_f0.hex_77.Thm_Formalism_FourierDecayAlt_P_Ux10_hpk_herm
import Theorems.hex_55.hex_62.Thm_Formalism_FourierDecayAlt_P_Ux1_hpk_herm
import Theorems.hex_7d.hex_eb.Thm_Formalism_FourierDecayAlt_P_Ux3_hpk_herm
import Theorems.hex_f9.hex_48.Thm_PI_PolynomialProperness_GN_hpk_herm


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
namespace Formalism.FourierDecayAlt.P.CutBP.TNM.HM
theorem _root_.solution (x : Fin (2 * r + k + 1) → ℂ) : herm (Hpk k r) x x = ((herm (Hpk k r) x x).re : ℂ) :=
  hb_self_real _ (hpk_herm k r) x
end Formalism.FourierDecayAlt.P.CutBP.TNM.HM
