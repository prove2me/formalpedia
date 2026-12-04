-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.TNM.HM.pW_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:57:58.44686+00:00
-- url     : https://prove2.me/submissions/fb8b77d1-9ed4-467b-afcb-2f90035032eb

import Definitions.hex_aa.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeas
import Definitions.hex_95.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_a9.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasHM
import Theorems.hex_01.hex_33.Thm_Formalism_FourierDecayAlt_P5_HerB_hb_smul_left
import Theorems.hex_16.hex_20.Thm_Formalism_FourierDecayAlt_P5_HerB_hb_sub_left
import Theorems.hex_5b.hex_3c.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_prW_eq
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_b1.hex_67.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_hzz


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
variable {k r : ℕ} {z e : Fin (2 * r + k + 1) → ℂ}
namespace Formalism.FourierDecayAlt.P.CutBP.TNM.HM
theorem _root_.solution (hzz : herm (Hpk k r) z z ≠ 0) (u : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) (pW k r z u) z = 0 := by
  unfold pW
  rw [Formalism.FourierDecayAlt.P.Dx2.DF.prW_eq, hb_sub_left, hb_smul_left, div_mul_cancel₀ _ hzz, sub_self]
end Formalism.FourierDecayAlt.P.CutBP.TNM.HM
