-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.eA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:29:07.461045+00:00
-- url     : https://prove2.me/submissions/b3911295-bebe-4909-babd-cd5d07ed747c

import Definitions.hex_84.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCut
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Theorems.hex_25.hex_a1.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_prWv_inW
import Theorems.hex_42.hex_58.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_herm_prWv
import Theorems.hex_20.hex_e7.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_eq_sum_herm_smul_frame_of_inW
import Theorems.hex_4b.hex_2c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_frame_inW
import Theorems.hex_64.hex_3c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_ebM_sum_right
import Theorems.hex_a2.hex_a3.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_GW_ebM
import Theorems.hex_3e.hex_ee.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_ecOp_sum
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {z z' : Fin (2 * r + k + 1) → ℂ}
  {π : B.Mat k r → (Wp →L[ℂ] Wp)} {π' : B.Mat k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
theorem _root_.solution (hz : inWb k r z) (hT : 0 < Tz k r z) (hR : Qr.IsRepW k r z π) {F : Fin k → Fin (2 * r + k + 1) → ℂ}
    (hF : Q.IsFrameOf k r [z] F) (p : Fin k) (a : Fin (2 * r + k + 1) → ℂ) :
    P.QrD.ecOp π (ebM k r (F p) (SSn.prWv k r z a)) =
      ∑ s, star (herm (Hpk k r) a (F s)) • P.QrD.ecOp π (Q.unitB (Hpk k r) F p s) := by
  conv_lhs => rw [eq_sum_herm_smul_frame_of_inW hz hT hF (prWv_inW hz hT a)]
  rw [ebM_sum_right, ecOp_sum hR _ _ _ (fun s => GW_ebM (frame_inW hF p) (frame_inW hF s))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← herm_prWv (frame_inW hF s)]
  rfl
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
