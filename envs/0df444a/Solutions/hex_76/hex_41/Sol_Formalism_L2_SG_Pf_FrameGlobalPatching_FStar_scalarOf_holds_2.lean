-- Prove2me | solution 2 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.scalarOf_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:49:03.595427+00:00
-- url     : https://prove2.me/submissions/f7b6c7fb-1cf4-4298-9cf7-ab264d2ab055

import Mathlib
import Definitions.hex_04.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaK
import Definitions.hex_65.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmLocPf
import Definitions.hex_d7.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarGlob
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f5.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaS
import Theorems.hex_6d.hex_17.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_om_zcoef
import Theorems.hex_18.hex_1b.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_sgRel_iff
import Theorems.hex_d3.hex_ec.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_inv_last
import Theorems.hex_d0.hex_04.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_Zhat_swap
import Theorems.hex_33.hex_30.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_linIndep_swap
import Theorems.hex_02.hex_02.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_ab_of
import Theorems.hex_88.hex_a1.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_ab__of_5e0591d2c43e
import Theorems.hex_8c.hex_6a.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_omB_conv
import Theorems.hex_06.hex_12.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_ylift_dec
import Theorems.hex_b8.hex_00.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_ylift__dec_4969555de922
import Theorems.hex_dc.hex_cd.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaS_om__eq_54fa26184d7b
import Theorems.hex_16.hex_0f.Thm_Formalism_FourierDecayAlt_P_A5x2_inv_last
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_7c.hex_5a.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaCut_Xsp_of_frame
import Theorems.hex_e0.hex_6e.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_leadMinorE_full
import Theorems.hex_51.hex_92.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmP_exists_om
import Theorems.hex_83.hex_d0.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_omega_local_holds
import Theorems.hex_fc.hex_2b.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_starMinors_holds
import Theorems.hex_a4.hex_d5.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_star_frame_lead_minor
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_a3.hex_4d.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaCut_fvec_last__ee68012b45fb
import Theorems.hex_de.hex_77.Thm_P2M_Formalism_L2_SG_Pf_ScalarFramePf_GDl_top__38ffcdd986fb
import Theorems.hex_e6.hex_21.Thm_PI_PairCorankPos_W_linIndep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open BwdCut BwdBetaCut BwdBetaS OmP Formalism.L2.SG.Pf.ScalarFramePf Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
theorem _root_.solution : ScalarOf Zd u u' F0 what₂ := by
  intro γ Z F'₂ φ φ' Λ₂ hB β hβ hfr hO
  obtain ⟨hC, hZ, hS, hΛ₂, -, hT, hPD, hG⟩ := hB
  obtain ⟨hZd, hZ₁d, hx⟩ := starMinors_holds u u' F0 what₂ γ Z hZ
  have eA₂ : Zhat F0 F'₂.fl = Z := hS.1
  have hl1 := star_frame_lead_minor γ (D.R.rS + 1)
  have hlr := star_frame_lead_minor γ D.R.rS
  rw [FsLA.leadMinorE_full, FsLA.leadMinorE_full] at hl1
  have hdet1 : (Zhat F0 (repF γ).fl).det ≠ 0 := fun h0 => hZ₁d (hl1.trans h0)
  have hdet2 : (Zhat F0 F'₂.fl).det ≠ 0 := by rw [eA₂]; exact hZd
  have hρ : (Zhat F0 (repF γ).fl)⁻¹ (Fin.last _) (Fin.last _) = (Zhat F0 F'₂.fl)⁻¹ (Fin.last _) (Fin.last _) := by
    rw [inv_last, inv_last, div_eq_div_iff hdet1 hdet2, eA₂]
    have e1 : leadMinorE (Zhat F0 (repF γ).fl) D.R.rS = leadMinorE (starZh (frame (lf D F0)) (starFrame γ)) D.R.rS :=
      hlr.symm
    rw [e1, ← hl1]
    exact hx
  have hdet1' : (Zhat (repF γ).fl F0).det ≠ 0 := by
    rw [Zhat_swap, Matrix.det_conjTranspose]; exact star_ne_zero.2 hdet1
  have hdet2' : (Zhat F'₂.fl F0).det ≠ 0 := by
    rw [Zhat_swap, Matrix.det_conjTranspose]; exact star_ne_zero.2 hdet2
  have hσ : (Zhat (repF γ).fl F0)⁻¹ (Fin.last _) (Fin.last _) = (Zhat F'₂.fl F0)⁻¹ (Fin.last _) (Fin.last _) := by
    rw [Zhat_swap F0 (repF γ).fl, Zhat_swap F0 F'₂.fl, ← Matrix.conjTranspose_nonsing_inv,
      ← Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hρ]
  obtain ⟨Ω₁, hΩ₁⟩ := exists_om F0 (repF γ).fl hdet1
  obtain ⟨Ω₂, hΩ₂⟩ := exists_om F0 F'₂.fl hdet2
  obtain ⟨Ω'₁, hΩ'₁⟩ := exists_om (repF γ).fl F0 hdet1'
  obtain ⟨Ω'₂, hΩ'₂⟩ := exists_om F'₂.fl F0 hdet2'
  have hloc : Ω₂ - Ω₁ ∈ Xsp (lf D F0) :=
    omega_local_holds Zd u u' F0 what₂ hC.2.1 γ Z hZ F'₂ φ φ' hS hdet1 hZd Ω₂ Ω₁ hΩ₂ hΩ₁
  have hD1 : GDl (frame (lf D F0)) (frame (repF γ)) (D.R.rS + 1) = (Zhat F0 (repF γ).fl).det := by
    rw [GDl_top']; rfl
  have hD2 : GDl (frame (lf D F0)) (frame (liftF F'₂)) (D.R.rS + 1) = (Zhat F0 F'₂.fl).det := by
    rw [GDl_top']; rfl
  have hβΩ : β Ω'₁ - Ω'₂ ∈ Xsp (liftF F'₂) :=
    omB_conv β (by rw [hD1]; exact star_ne_zero.2 hdet1) (by rw [hD2]; exact star_ne_zero.2 hdet2)
      (BwdBetaS.om'_eq (F0 := F0) (repF γ) hdet1 hΩ'₁) (BwdBetaS.om'_eq (F0 := F0) (liftF F'₂) hdet2 hΩ'₂) hO
  have hli1 : LinearIndependent D.host.E (Sum.elim F0.fvec (repF γ).fl.fvec) :=
    PI.PairCorankPos.W.linIndep F0 (repF γ).fl hG
  have hli2 : LinearIndependent D.host.E (Sum.elim F0.fvec F'₂.fl.fvec) :=
    PI.PairCorankPos.W.linIndep F0 F'₂.fl hT.1.2.2
  have hzx : (repF γ).zt = (repF γ).fl.z := hPD.1.2
  have hω₂ := om_zcoef F0 F'₂.fl hdet2 hΩ₂
  have hω'₂ := om_zcoef F'₂.fl F0 hdet2' hΩ'₂
  have hω₁ := om_zcoef F0 (repF γ).fl hdet1 hΩ₁
  have hω'₁ := om_zcoef (repF γ).fl F0 hdet1' hΩ'₁
  rw [hρ] at hω₁
  rw [hσ] at hω'₁
  have hβz : β (repF γ).fl.z = F'₂.fl.z := by
    have := hfr (Fin.last _)
    rwa [BwdBetaCut.fvec_last', BwdBetaCut.fvec_last'] at this
  have hXβ := BwdBetaCut.Xsp_of_frame β (repF γ) (liftF F'₂) hfr
  intro y1 hy1 y2 hy2 y1' hy1' y2'' hy2'' h12 h2'' α α'
  obtain ⟨x₁, hx₁, a, rfl⟩ := BwdBetaS.ylift_dec γ.lam (lf D F0) (repF γ) rfl hzx hdet1 hΩ₁ hy1
  obtain ⟨x₂, hx₂, b, rfl⟩ := BwdBetaS.ylift_dec Λ₂ (lf D F0) (liftF F'₂) rfl rfl hdet2 hΩ₂ hy2
  obtain ⟨x₁', hx₁', a', rfl⟩ := BwdBetaS.ylift'_dec γ.lam (lf D F0) (repF γ) rfl hzx hdet1' hΩ'₁ hy1'
  obtain ⟨x₂'', hx₂'', b', rfl⟩ := BwdBetaS.ylift'_dec Λ₂ (lf D F0) (liftF F'₂) rfl rfl hdet2' hΩ'₂ hy2''
  have hab : a = b := ab_of F0 F'₂.fl hx₁ hx₂ hω₂ hloc h12 hli2
  have hβx : β x₁' ∈ F'₂.fl.X := by
    have : β x₁' ∈ (Xsp (repF γ)).map (β : (VS D).V →ₗ[D.host.E] (VS D).V) := Submodule.mem_map_of_mem hx₁'
    rw [hXβ] at this; exact this
  have hab' : a' = b' :=
    ab'_of F0 (repF γ).fl F'₂.fl β hβx hx₂'' hβz hω'₂ hβΩ h2'' (BwdBetaS.linIndep_swap F0 F'₂.fl hli2)
  subst hab
  subst hab'
  rw [sgRel_iff (lf D F0) (repF γ) rfl hzx hli1 hω₁ hω'₁ hx₁ hx₁' a a' α α',
    sgRel_iff (lf D F0) (liftF F'₂) rfl rfl hli2 hω₂ hω'₂ hx₂ hx₂'' a a' α α']
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
