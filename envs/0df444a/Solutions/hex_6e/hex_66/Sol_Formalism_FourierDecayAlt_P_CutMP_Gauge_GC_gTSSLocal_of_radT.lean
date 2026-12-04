-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gTSSLocal_of_radT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:37:12.279421+00:00
-- url     : https://prove2.me/submissions/639c2d7e-cf29-4c29-83a1-da4434007b0b

import Definitions.hex_e6.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSLSliceDZ
import Definitions.hex_da.hex_ab.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSLSliceSS
import Definitions.hex_19.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSLMat
import Definitions.hex_63.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSLocal
import Theorems.hex_a9.hex_05.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_second_shift_matrix_form
import Theorems.hex_39.hex_c5.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_second_shift_slice_derivative
import Theorems.hex_47.hex_31.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_second_shift_slice_operator
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution : GTCLRadT → GTSSLocal := by
  intro hT Wp Wq _ _ _ _ _ _ P Bs X d hG e he _
  obtain ⟨hP, hk, hC, -⟩ := id hG
  have hX : ∀ (Y : ℂ) (a b : Fin 2), SliceLoc P Bs (X.t Y a b) := fun Y a b =>
    second_shift_slice_derivative Wp Wq P Bs hP _ (hT Wp Wq P Bs hP hk hC X Y a b)
  exact second_shift_matrix_form Wp Wq P Bs X d hG e he
    (second_shift_slice_operator Wp Wq P Bs X d hG hX)
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
