-- Prove2me | solution 1 for GlobalTheory.Dieu.exists_etDual_of_conn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T03:34:35.371957+00:00
-- url     : https://prove2.me/submissions/d2ebaf63-d556-44a2-b07a-61576679f6f1

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_6e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRedDual
import Definitions.hex_81.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupBaseChangeIsConnIsEtPerfectStatement
import Definitions.hex_90.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDieudonneTransposeSemilinearHomDualGroupsStatement
import Definitions.hex_5c.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDieudonneTransposeOfHomEqCompDualHomStatement
import Definitions.hex_1b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDieudonneTransposeCompStatement
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDieudonneTransposeEqRigidifiedExtensionPullStatement
import Definitions.hex_16.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDieudonneTransposeAbsFrobeniusApplyFStatement
import Definitions.hex_11.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtDualOfConn
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_12.hex_e2.Thm_GlobalTheory_ChartCmp_JEq_refl
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_dd.hex_74.Thm_GlobalTheory_GradedPieces_Diag_refl
import Theorems.hex_7a.hex_d4.Thm_GlobalTheory_HermLB_Isometric_refl
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_e5.hex_21.Thm_GlobalTheory_SameForm_refl
import Theorems.hex_c2.hex_6b.Thm_GlobalTheory_ShFam_Pad_Guard_SameFlags_refl
import Theorems.hex_ca.hex_bb.Thm_GlobalTheory_T_etaleDieudonneTranspose_absFrobenius_apply_F
import Theorems.hex_57.hex_7a.Thm_GlobalTheory_ThetaDictCompare_SameVal_refl
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_7d.hex_23.Thm_GlobalTheory_Vert_VertDiv_IsIsom_refl
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.Dieu.EtFromConn
open GlobalTheory GlobalTheory.Dieu
namespace GlobalTheory.Dieu
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (B : Base p (fun _ _ G => G.IsConn)),
    ∃ C : Base p (fun _ _ G => G.IsEt), C.EtDual B := by
  intro p _ B
  refine ⟨EtFromConn.etBase B, fun G h hd hG => LinearEquiv.refl _ _, fun G h hd hG => ⟨?_, ?_⟩⟩
  · intro x y
    exact GlobalTheory.T.etaleDieudonneTranspose_absFrobenius_apply_F p B _ G h x _ (EtFromConn.isTr_tr B h h _ x) y
  · intro H h' hd' hH f x y
    exact LinearMap.congr_fun (EtFromConn.tr_ofHom B h h' f x) y
end GlobalTheory.Dieu
