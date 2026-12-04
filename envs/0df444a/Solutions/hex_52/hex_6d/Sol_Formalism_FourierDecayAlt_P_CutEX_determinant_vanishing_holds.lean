-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutEX.determinant_vanishing_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:52:38.697953+00:00
-- url     : https://prove2.me/submissions/7873f806-cddd-4d38-9510-89a1ebdb3cc7

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_a6.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostermanDensityOfParts
import Definitions.hex_75.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceContOn
import Definitions.hex_7b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddedGroupMeasurePreserving
import Definitions.hex_6d.hex_2d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXp
import Theorems.hex_d0.hex_53.Thm_Formalism_FourierDecayAlt_P_JCTx6_Link2_ptScal_ne
import Theorems.hex_2d.hex_c3.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_lh_unit
import Theorems.hex_a9.hex_ce.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_ptScal_ne
import Theorems.hex_f1.hex_6f.Thm_Formalism_FourierDecayAlt_P_PBM_hMat_det_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutEX
theorem _root_.solution : ZxDet := by
  intro r h hh v
  unfold PBQ.zxH
  rw [Matrix.det_reindex_self, Matrix.det_mul]
  exact mul_ne_zero (LeftFubiniLemmas.lh_unit _ v).ne_zero
    (Formalism.FourierDecayAlt.P.PBM.hMat_det_ne _ _ (fun a => Formalism.FourierDecayAlt.P.PBJ.Asm.ptScal_ne h hh.1 a a.isLt))
end Formalism.FourierDecayAlt.P.CutEX
