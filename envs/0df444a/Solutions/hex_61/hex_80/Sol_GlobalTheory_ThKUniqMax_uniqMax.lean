-- Prove2me | solution 1 for GlobalTheory.ThKUniqMax.uniqMax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:53:36.960254+00:00
-- url     : https://prove2.me/submissions/90f6bd86-8743-4402-91a5-1cc0fc755b63

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_82.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationCmExtensionStatement
import Definitions.hex_5b.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPolynomialSubmoduleMatching
import Theorems.hex_ba.hex_57.Thm_GlobalTheory_ThKUniqMax_det_ne_zero_of_hasSig
import Theorems.hex_0d.hex_26.Thm_GlobalTheory_ThKUniqMax_det_ne_zero_of_map
import Theorems.hex_8c.hex_1c.Thm_GlobalTheory_ThKUniqMax_resEtaPow_div
import Theorems.hex_00.hex_2e.Thm_GlobalTheory_ThKUniqMax_isHecke_div
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_9e.hex_70.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_skew
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_GramDet_det_ne_zero_of_hasSig
import Theorems.hex_76.hex_24.Thm_GlobalTheory_GramDet_det_ne_zero_of_map
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_ab.hex_59.Thm_GlobalTheory_LinBarCoords_det_ne_zero_of_hasSig
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_d8.hex_8c.Thm_GlobalTheory_T_weil_representation_cm_extension
import Theorems.hex_0f.hex_78.Thm_GlobalTheory_ThK_Check_isHecke_div
import Theorems.hex_ee.hex_f5.Thm_GlobalTheory_WeilSchrodingerHerm_det_ne_zero_of_hasSig
import Theorems.hex_3b.hex_dc.Thm_GlobalTheory_det_ne_zero_of_hasSig


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.ThKUniqMax
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThKUniqMax
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsTriple B G X om om' → ∀ (v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F) (P P' : Submodule ℂ ((Fin a × Fin (a + a') → Fv F v) → ℂ)), Maximal (fun Q => GlobalTheory.Published.ThetaSub om v Q ∧ Q ≠ SB _) P → Maximal (fun Q => GlobalTheory.Published.ThetaSub om v Q ∧ Q ≠ SB _) P' → P = P' := by
  intro hK F E _ _ _ _ _ σ B a a' G X om om' hT v P P' hP hP'
  let w0 := (inferInstance : Nonempty (InfinitePlace F)).some
  have hVd : G.V.J.det ≠ 0 := det_ne_zero_of_map _ (B.emb w0).1 (det_ne_zero_of_hasSig (hT.geo.hV.sig w0))
  have hWd : G.W.J.det ≠ 0 := by
    have := det_ne_zero_of_hasSig (hT.geo.hW.sig w0)
    rw [Matrix.det_smul] at this
    exact det_ne_zero_of_map _ _ (right_ne_zero_of_mul this)
  exact GlobalTheory.T.weil_representation_cm_extension hK.base hK.howeDualityUnitary hK.minguezThetaGL F E σ hT.base.cm a (a + a') G.V G.W G.M B.ψ
    X.β (X.β / X.α) om hT.base.std hT.geo.hV.herm hVd hT.geo.hW.skew hWd hT.chars.resβ
    (resEtaPow_div hT.chars.resβ hT.chars.resα) hT.chars.heckeβ (isHecke_div hT.chars.heckeβ hT.chars.heckeα) hT.weil v P P' hP hP'
end GlobalTheory.ThKUniqMax
