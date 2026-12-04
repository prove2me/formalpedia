-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.ecOp_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:30:06.352754+00:00
-- url     : https://prove2.me/submissions/89f01122-fe31-4669-af91-27d64077df2f

import Definitions.hex_84.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCut
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Theorems.hex_c5.hex_b7.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_hpart1_add
import Theorems.hex_ad.hex_07.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_hpart2_add
import Theorems.hex_86.hex_ab.Thm_Formalism_FourierDecayAlt_P_LieDecompositionLocal_hpart1_add
import Theorems.hex_5e.hex_fe.Thm_Formalism_FourierDecayAlt_P_LieDecompositionLocal_hpart2_add
import Theorems.hex_01.hex_0f.Thm_Formalism_FourierDecayAlt_P_differential_operator_linear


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
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {z : Fin (2 * r + k + 1) → ℂ} {π : B.Mat k r → (W →L[ℂ] W)}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
theorem _root_.solution (hR : Qr.IsRepW k r z π) {Z Z' : B.Mat k r} (h : GW k r z Z) (h' : GW k r z Z') :
    P.QrD.ecOp π (Z + Z') = P.QrD.ecOp π Z + P.QrD.ecOp π Z' := by
  unfold P.QrD.ecOp
  rw [hpart1_add, hpart2_add, (P.differential_operator_linear W k r z π hR _ _ h.1 h'.1).1,
    (P.differential_operator_linear W k r z π hR _ _ h.2 h'.2).1, smul_add]
  abel
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
