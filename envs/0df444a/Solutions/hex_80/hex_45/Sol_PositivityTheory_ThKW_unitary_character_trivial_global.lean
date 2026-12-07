-- Prove2me | solution 1 for PositivityTheory.ThKW.unitary_character_trivial_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:49:09.541528+00:00
-- url     : https://prove2.me/submissions/c552decf-4e1a-4027-9a6b-bafa6610a3ed

import Definitions.hex_e3.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_UnitaryCharEqOneOfTrivialRationalSplitPlace
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_c3.hex_33.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_UnitaryCharacterTrivialGlobal
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_7f.hex_67.Thm_Formalism_IndefR_Bridge_ClassPres_span_eq
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_68.hex_72.Thm_Formalism_L2_DIV_cT_add
import Theorems.hex_eb.hex_65.Thm_Formalism_L2_DIV_cT_smul
import Theorems.hex_e2.hex_c4.Thm_Formalism_L2_Fam_ThC_ga_ext
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_19.hex_6e.Thm_GlobalTheory_AdelicOrbit_parts_inj
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_e8.hex_4f.Thm_GlobalTheory_Mem_VolSplit_exists_adelic_split
import Theorems.hex_d5.hex_14.Thm_GlobalTheory_OpTrace_finite_range
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_a4.hex_7b.Thm_GlobalTheory_PlaceIdem_parts_inj
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_3b.hex_66.Thm_GlobalTheory_RealApprox_dense_inf
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_d0.hex_34.Thm_GlobalTheory_SplitCharTrivial_cut_rf
import Theorems.hex_0d.hex_0c.Thm_GlobalTheory_SplitCharTrivial_cut_val
import Theorems.hex_49.hex_33.Thm_GlobalTheory_SplitCharTrivial_eq_one_of_idem
import Theorems.hex_ed.hex_b5.Thm_GlobalTheory_SplitCharTrivial_eq_one_rat
import Theorems.hex_8f.hex_df.Thm_GlobalTheory_SplitCharTrivial_exists_seq
import Theorems.hex_aa.hex_1b.Thm_GlobalTheory_SplitCharTrivial_map_cut
import Theorems.hex_b7.hex_de.Thm_GlobalTheory_SplitCharTrivial_map_sub_one
import Theorems.hex_35.hex_54.Thm_GlobalTheory_SplitCharTrivial_tendsto_UJ
import Theorems.hex_6c.hex_4a.Thm_GlobalTheory_SplitCharTrivial_tendsto_rf
import Theorems.hex_f3.hex_ff.Thm_GlobalTheory_SplitDetCharF_sig_invol
import Theorems.hex_91.hex_80.Thm_GlobalTheory_SplitDetCharF_sig_ne
import Theorems.hex_b9.hex_cc.Thm_GlobalTheory_SplitDetChar_cut_val
import Theorems.hex_67.hex_2c.Thm_GlobalTheory_SplitRepsOpen_tendsto_one_of_cong
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_24.hex_4a.Thm_GlobalTheory_T_exists_unitary_adelic_decomposition_split_support
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_22.hex_7c.Thm_GlobalTheory_UnRep_isUnE_eq_prod_refl
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_UnitarySplit_ga_ext
import Theorems.hex_4e.hex_5f.Thm_GlobalTheory_UnitarySplit_parts_inj
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_0f.hex_53.Thm_PI_OmLocU_Red_sig_ne
import Theorems.hex_a0.hex_2b.Thm_PI_PrimeLogOverPWork_u3
import Theorems.hex_e2.hex_b0.Thm_PositivityTheory_ThKW_GenA_isUnE_iff
import Theorems.hex_0d.hex_80.Thm_PositivityTheory_ThKW_SplitChar_eq_one_of_idem
import Theorems.hex_b2.hex_9d.Thm_PositivityTheory_ThKW_SplitChar_eq_one_rat
import Theorems.hex_dd.hex_f4.Thm_PositivityTheory_ThKW_SplitChar_fin_pInf
import Theorems.hex_c3.hex_a5.Thm_PositivityTheory_ThKW_SplitChar_ga_ext
import Theorems.hex_9b.hex_b5.Thm_PositivityTheory_ThKW_SplitChar_inf_pInf
import Theorems.hex_4a.hex_d7.Thm_PositivityTheory_ThKW_SplitChar_isHermForm
import Theorems.hex_12.hex_66.Thm_PositivityTheory_ThKW_SplitChar_isUnA_iff
import Theorems.hex_7d.hex_37.Thm_PositivityTheory_ThKW_SplitChar_isUnE_iff
import Theorems.hex_6b.hex_ca.Thm_PositivityTheory_ThKW_SplitChar_mt_ratPt
import Theorems.hex_33.hex_6c.Thm_PositivityTheory_ThKW_SplitChar_parts_inj
import Theorems.hex_a5.hex_25.Thm_PositivityTheory_ThKW_SplitChar_ratPt_mem
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory.ThKW.SplitChar Filter Topology GlobalTheory.UnRep
open GlobalTheory.SplitCharTrivial (cut cutH cut_val cT_add cT_smul rf tendsto_UJ tendsto_rf norm_cut cut_rf exists_seq map_sub_one map_cut)
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000
namespace PositivityTheory.ThKW
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E),
    _root_.UpperTheory.TP.W.GoodK σ B → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
      ∀ ν : Formalism.IndefR.DatumF.GAF σ J →* Circle, Continuous ν → (∀ γ ∈ Formalism.IndefR.DatumF.GQF σ J, ν γ = 1) →
        (∀ e, Formalism.IndefR.DatumF.IsSplitIdemF σ e → ∀ g, Formalism.IndefR.DatumF.SuppAtF σ e J g → ν g = 1) → ∀ g, ν g = 1 := by
  intro F E _ _ _ _ _ σ B hB n J hJ
  have hcm := hB.cm
  have hσ := GlobalTheory.SplitDetCharF.sig_invol hcm
  obtain ⟨c, rfl⟩ : ∃ c : E ≃ₐ[F] E, (c : E →ₐ[F] E) = σ :=
    ⟨AlgEquiv.ofAlgHom σ σ (AlgHom.ext hσ) (AlgHom.ext hσ), rfl⟩
  intro ν hν hq hs
  have hH := isHermForm hcm hJ
  obtain ⟨e, he⟩ := GlobalTheory.Mem.VolSplit.exists_adelic_split F E (c : E →ₐ[F] E) n J
  have he1 : ∀ g, (Formalism.IndefR.DatumF.mtF _ J g).map (Formalism.IndefR.DatumF.infPartF F E) = (HA.mat _ _ J (e g).1).1 :=
    fun g => (he g).2.symm
  have he2 : ∀ g, (Formalism.IndefR.DatumF.mtF _ J g).map (Formalism.IndefR.DatumF.finPartF F E) = (HA.mat _ _ J (e g).2).1 :=
    fun g => (he g).1.symm
  have hc1 : Continuous fun x : HA (Ainf F) (c : E →ₐ[F] E) J => ν (e.symm (x, 1)) :=
    hν.comp (e.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have hc2 : Continuous fun x : HA (Af F) (c : E →ₐ[F] E) J => ν (e.symm (1, x)) :=
    hν.comp (e.symm.continuous.comp (continuous_const.prodMk continuous_id))
  have hinf : ∀ x, ν (e.symm (x, 1)) = 1 := by
    have hd := GlobalTheory.RealApprox.dense_inf F E (c : E →ₐ[F] E) hσ (GlobalTheory.SplitDetCharF.sig_ne hcm) J
      (Matrix.ext fun i j => hJ.1 i j) hJ.2
    refine fun x => hd.induction (P := fun x => ν (e.symm (x, 1)) = 1) ?_ (isClosed_eq hc1 continuous_const) x
    rintro x ⟨γ, hγ, hx⟩
    obtain ⟨l, hl, e'⟩ := GlobalTheory.UnRep.isUnE_eq_prod_refl _ _ c n Jᵀ hH γ.1 ((isUnE_iff γ).2 hγ)
    have h3 := eq_one_rat hcm hH hν hq hs l hl (ratPt γ hγ) (by rw [← e']; rfl)
    have h4 : e.symm (x, 1) = pInf _ J (ratPt γ hγ) := by
      refine ga_ext ?_ ?_
      · rw [he1, e.apply_symm_apply, inf_pInf, mt_ratPt]
        refine (congrArg Units.val hx).symm.trans ?_
        ext i j
        exact (Algebra.TensorProduct.map_tmul _ _ _ _ |>.trans (by rw [map_one]; rfl)).symm
      · rw [he2, e.apply_symm_apply, fin_pInf]
        rfl
    rw [h4, h3]
  have hsplit : ∀ g, ν g = ν (e.symm (1, (e g).2)) := fun g => by
    have : g = e.symm ((e g).1, 1) * e.symm (1, (e g).2) := by
      rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul, Prod.mk.eta, e.symm_apply_apply]
    conv_lhs => rw [this, map_mul, hinf, one_mul]
  let μ : HA (Af F) (c : E →ₐ[F] E) J →* Circle := ν.comp (e.symm.toMonoidHom.comp (MonoidHom.inr _ _))
  have hμ : ∀ x, μ x = ν (e.symm (1, x)) := fun _ => rfl
  intro g
  rw [hsplit, ← hμ]
  generalize (e g).2 = x
  let L : Submodule (𝓞 E) (Fin n → E) := Submodule.span (𝓞 E) (Set.range (Pi.basisFun E (Fin n)))
  have hfg : L.FG := Submodule.fg_span (Set.finite_range _)
  have hsp : Submodule.span E (L : Set (Fin n → E)) = ⊤ := by
    rw [Submodule.span_span_of_tower, (Pi.basisFun E (Fin n)).span_eq]
  choose γ h k u1 u2 u3 hg hsup hk hk' using fun N : ℕ => GlobalTheory.T.exists_unitary_adelic_decomposition_split_support F E c n Jᵀ hH hcm.2.2.1 L hfg hsp
    (HA.mat _ _ J x) N.factorial ((isUnA_iff _).2 (show HR (Af F) (c : E →ₐ[F] E) J from x).2) N.factorial_pos
  let k' : ℕ → HA (Af F) (c : E →ₐ[F] E) J := fun N => (⟨k N, (isUnA_iff _).1 (u3 N)⟩ : HR (Af F) (c : E →ₐ[F] E) J)
  have h1 : ∀ N, μ x = μ (k' N) := fun N => by
    let h' : HA (Af F) (c : E →ₐ[F] E) J := (⟨h N, (isUnA_iff _).1 (u2 N)⟩ : HR (Af F) (c : E →ₐ[F] E) J)
    let r := ratPt (γ N) ((isUnE_iff _).1 (u1 N))
    have ex : x = (e r).2 * h' * k' N := by
      refine Subtype.ext (Units.ext ((hg N).trans ?_))
      change _ = (HA.mat _ _ J (e r).2).1 * (h N).1 * (k N).1
      rw [← he2, mt_ratPt]
      congr 2
    have a1 : μ (e r).2 = 1 := by rw [hμ, ← hsplit]; exact hq _ (ratPt_mem _ _)
    have a2 : μ h' = 1 := by
      obtain ⟨ε, b1, b2, b3, b4⟩ := hsup N
      refine eq_one_of_idem hcm hs ε b1 b2 (fun v hv => (b3 v hv).1) (e.symm (1, h')) ?_
      ext i j
      rw [Matrix.smul_apply, smul_eq_mul]
      refine parts_inj _ _ ?_ ?_
      · have h6 : (Formalism.IndefR.DatumF.mtF _ J (e.symm (1, h'))).map (Formalism.IndefR.DatumF.infPartF F E) = 1 := by
          rw [he1, e.apply_symm_apply]; rfl
        rw [RingHom.map_mul, map_sub_one, h6, sub_self, Matrix.zero_apply, mul_zero]
      · have h6 : (Formalism.IndefR.DatumF.mtF _ J (e.symm (1, h'))).map (Formalism.IndefR.DatumF.finPartF F E) = (h N).1 := by
          rw [he2, e.apply_symm_apply]; rfl
        rw [RingHom.map_mul, map_sub_one, h6]
        exact congrFun (congrFun b4 i) j
    rw [ex, map_mul, map_mul, a1, a2, one_mul, one_mul]
  have t1 := GlobalTheory.SplitRepsOpen.tendsto_one_of_cong F E L hfg hsp (fun N => (k N).1) hk
  have t2 := GlobalTheory.SplitRepsOpen.tendsto_one_of_cong F E L hfg hsp (fun N => ((k N)⁻¹).1) fun N z hz => by
    obtain ⟨y, hy, e'⟩ := hk N _ (hk' N z hz)
    refine ⟨-y, neg_mem hy, ?_⟩
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at e'
    rw [neg_nsmul, ← e', neg_sub]
  have t3 : Tendsto k' atTop (𝓝 1) :=
    tendsto_UJ (sigR (Af F) (c : E →ₐ[F] E)) (JR (Af F) J) t1 t2
  have t := (hc2.tendsto _).comp t3
  have h0 : ν (e.symm (1, 1)) = 1 := by rw [← hμ, map_one]
  rw [h0] at t
  exact tendsto_nhds_unique (tendsto_const_nhds.congr h1) t
end PositivityTheory.ThKW
