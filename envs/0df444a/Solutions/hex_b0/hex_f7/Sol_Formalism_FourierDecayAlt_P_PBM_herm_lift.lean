-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.herm_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:03:44.853043+00:00
-- url     : https://prove2.me/submissions/de90f01f-b8d3-446c-bc77-9011ea82658a

import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_b4.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn
import Theorems.hex_92.hex_59.Thm_Formalism_FourierDecayAlt_P_PBM_liftVec_eq_jV
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_90.hex_af.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_jV
import Theorems.hex_77.hex_43.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_jV_wbPart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k j : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (u u' : Fin (2 * 0 + k + 1) → ℂ) :
    herm (Hpk k (j + 0)) (liftVec k j 0 u) (liftVec k j 0 u') = herm (Hpk k 0) u u' := by
  rw [liftVec_eq_jV, liftVec_eq_jV, TwoByOneBlock.herm_jV]
  have h0 : ∀ v : Fin (2 * 0 + k + 1) → ℂ, TwoByOneBlock.jV k 0 (wbPart k 0 v) = v := fun v =>
    TwoByOneBlock.jV_wbPart (fun i hi => by omega)
  conv_rhs => rw [← h0 u, ← h0 u', TwoByOneBlock.herm_jV]
end Formalism.FourierDecayAlt.P.PBM
