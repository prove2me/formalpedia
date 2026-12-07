-- Prove2me | solution 1 for GlobalTheory.TorFin.line_mulVec_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:26:39.399357+00:00
-- url     : https://prove2.me/submissions/257dceef-2a6a-4192-b79c-cceea4e20d40

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_71.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchUnipotentRadicalMem
import Definitions.hex_bd.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviLineEigenvectorAdelicPoint
import Theorems.hex_65.hex_2a.Thm_GlobalTheory_TorFin_exp_mulVec_eigen
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_38.hex_0a.Thm_GlobalTheory_AdelicU_Supp_adTens_ext
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_ba.hex_bb.Thm_GlobalTheory_AdelicU_matHom_proj
import Theorems.hex_23.hex_28.Thm_GlobalTheory_AdelicU_matHom_projArch
import Theorems.hex_37.hex_d0.Thm_GlobalTheory_AdelicU_projArch_embArch_ne
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_e4.hex_15.Thm_GlobalTheory_Mem_VolExists_infEmb_bijective
import Theorems.hex_a6.hex_f7.Thm_GlobalTheory_Mem_VolExists_infEmb_tmul
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_5e.hex_be.Thm_GlobalTheory_Orb_archMat_apply
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_90.hex_db.Thm_GlobalTheory_TauLat_map_mulVec
import Theorems.hex_93.hex_0e.Thm_GlobalTheory_TorFin_compFin_extZeroArch
import Theorems.hex_8b.hex_b4.Thm_GlobalTheory_TorFin_compInf_extZeroArch_ne
import Theorems.hex_3d.hex_33.Thm_GlobalTheory_TorFin_compInf_extZeroArch_self
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul



set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory.Orb (archMat)
noncomputable section
open GlobalTheory GlobalTheory.TorFin
namespace GlobalTheory.TorFin
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (x : Fin n → E) (w : InfinitePlace F) (τ : EmbOver E w)
      (Y : Matrix (Fin n) (Fin n) ℂ) (l : ℂ), Y *ᵥ (fun i => τ.1 (x i)) = l • (fun i => τ.1 (x i)) →
      ∀ β : ℝ → GAd σ J, GlobalTheory.LeviHC.IsLineOf σ J τ Y β → ∀ s, ∃ t : AF F ⊗[F] E,
        (matHom _ σ J (β s)).1 *ᵥ (fun i => inclR (F := F) (AF F) (x i)) = t • fun i => inclR (F := F) (AF F) (x i) := by
  intro F E _ _ _ _ _ σ hσ n J x w τ Y l hY β hβ s
  classical
  obtain ⟨y, hg, hy⟩ := hβ s
  obtain ⟨c, hc⟩ := exp_mulVec_eigen (s • Y) (fun i => τ.1 (x i)) (s • l) (by
    rw [Matrix.smul_mulVec, hY, smul_assoc])
  rw [← hy] at hc
  set g := β s
  set M : Matrix (Fin n) (Fin n) (AF F ⊗[F] E) := (matHom (AF F) σ J g).1 with hM
  have hinf : ∀ u, M.map (compInf F E u) = (matHom _ σ J (projArch σ J u g)).1 := fun u =>
    (congrArg Units.val (matHom_projArch σ J u g)).symm
  have hinf_ne : ∀ u, u ≠ w → M.map (compInf F E u) = 1 := fun u hu => by
    rw [hinf u, hg, projArch_embArch_ne σ J hu, map_one]; rfl
  have hfin : ∀ v, M.map (compFin F E v) = 1 := fun v => by
    have h := matHom_proj σ J v g
    rw [hg, proj_embArch, map_one, ← hg] at h
    exact (congrArg Units.val h).symm
  let Φ : AF F ⊗[F] E →+* ℂ := (infEmb τ).comp (compInf F E w)
  have hΦM : M.map Φ = archMat σ J τ y := by
    rw [GlobalTheory.Orb.archMat_apply, ← projArch_embArch_self σ J w y, ← hg, ← hinf w, Matrix.map_map]; rfl
  have hΦi : ∀ e : E, Φ (inclR (F := F) (AF F) e) = τ.1 e := fun e => by
    change infEmb τ ((1 : w.Completion) ⊗ₜ[F] e) = τ.1 e
    rw [infEmb_tmul, map_one, one_mul]
  have key : ∀ z : AF F ⊗[F] E, (∀ u, u ≠ w → compInf F E u z = 0) → (∀ v, compFin F E v z = 0) → Φ z = 0 → z = 0 :=
    fun z h1 h2 h3 => GlobalTheory.AdelicU.Supp.adTens_ext (fun u => by
      by_cases hu : u = w
      · subst hu
        rw [map_zero]
        exact (GlobalTheory.AdelicU.infEmb_bijective hσ τ).1 (h3.trans (map_zero _).symm)
      · rw [h1 u hu, map_zero]) fun v => by rw [h2 v, map_zero]
  obtain ⟨e, he⟩ := (GlobalTheory.AdelicU.infEmb_bijective hσ τ).2 (c - 1)
  refine ⟨1 + extZeroArch w e, funext fun i => sub_eq_zero.1 (key _ (fun u hu => ?_) (fun v' => ?_) ?_)⟩
  · rw [map_sub, RingHom.map_mulVec, hinf_ne u hu, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, map_mul, map_add,
      compInf_extZeroArch_ne hu e, map_one, add_zero, one_mul, Function.comp_apply, sub_self]
  · rw [map_sub, RingHom.map_mulVec, hfin v', Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, map_mul, map_add,
      compFin_extZeroArch w v' e, map_one, add_zero, one_mul, Function.comp_apply, sub_self]
  · have hΦe : Φ (extZeroArch w e) = c - 1 := by
      change infEmb τ (compInf F E w (extZeroArch w e)) = c - 1
      rw [compInf_extZeroArch_self, he]
    have h1 : (Φ ∘ fun j => inclR (F := F) (AF F) (x j)) = fun j => τ.1 (x j) := funext fun j => hΦi (x j)
    rw [map_sub, RingHom.map_mulVec, hΦM, h1, hc, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
      map_add, hΦe, map_one, hΦi]
    ring
end GlobalTheory.TorFin
