-- Prove2me | solution 1 for GlobalTheory.FrobFilt.eq_zero_of_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T22:34:02.522683+00:00
-- url     : https://prove2.me/submissions/ad514524-9642-4369-bc96-308ff13a4458

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_d3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPresentationExistsStatement
import Definitions.hex_89.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelFrobeniusNoEmbedding
import Theorems.hex_6b.hex_57.Thm_P2M_GlobalTheory_FrobFilt_bijective_app_of_isIso_pullback___09c188f1c594
import Theorems.hex_8e.hex_40.Thm_GlobalTheory_FrobFilt_isGenSpecial_fromSpec
import Theorems.hex_d6.hex_e7.Thm_GlobalTheory_FrobFilt_exists_basicOpen_eq_inf_gen
import Theorems.hex_84.hex_2b.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_exists_pow_smul_eq_zero
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_3c.hex_c0.Thm_Formalism_L2_Col_exists_pow_smul_eq_zero
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_3a.hex_84.Thm_GlobalTheory_AbLaw_SecOn_exists_pow_smul_eq_zero
import Theorems.hex_d0.hex_cf.Thm_GlobalTheory_AbLaw_lbSheaf_isQuasicoherent
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_13.hex_95.Thm_GlobalTheory_AmpleSpread_exists_basicOpen_le
import Theorems.hex_66.hex_a1.Thm_GlobalTheory_ArcPoint_mem_of_pow_mem
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_75.hex_a7.Thm_GlobalTheory_CubeLift_app_app
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_9a.hex_0e.Thm_GlobalTheory_Ex_ArcLift_mem_of_pow_mem
import Theorems.hex_5b.hex_ca.Thm_GlobalTheory_Ex_ExtModel_mem_of_pow_mem
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_4f.hex_84.Thm_GlobalTheory_GenericFreeness_HasBasisAway_exists_pow_smul_eq_zero
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_cd.hex_46.Thm_GlobalTheory_IsInvariantSection_basicOpen_le
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_cd.hex_8a.Thm_GlobalTheory_KS_EpsDer_app_res
import Theorems.hex_df.hex_e2.Thm_GlobalTheory_LocDerExt_app_res
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_31.hex_96.Thm_GlobalTheory_QCoh_Qcqs_app_res
import Theorems.hex_a3.hex_d2.Thm_GlobalTheory_QCoh_exists_pow_smul_eq_zero
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_09.hex_01.Thm_GlobalTheory_SS_OrdProd_app_res
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_VB_IsVB_isQuasicoherent
import Theorems.hex_6b.hex_19.Thm_GlobalTheory_VB_Sub_isQuasicoherent
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_01.hex_51.Thm_GlobalTheory_ZH_TorsionValue_mem_ker
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_62.hex_cd.Thm_GlobalTheory_ZH_app_res
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_b9.hex_65.Thm_GlobalTheory_mem_range_of_forall_height_eq_one_of_projective
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_34.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_app_res
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_15.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Out_InhTate_app_res
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.FrobFilt
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.FrobFilt
open TopologicalSpace
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : GlobalTheory.Vert.Model O}
namespace GlobalTheory.FrobFilt
theorem _root_.solution (hB : GlobalTheory.IsNormalScheme B.X) (P : Pres B) {W : B.X.Opens}
    (hW : IsAffineOpen W) [Nonempty W] [Module.Free Γ(B.X, W) Γ(P.E, W)]
    [Module.Free Γ(B.X, W) Γ(P.E', W)] (s : Γ(P.mod, W))
    (hs : ∀ x ∈ W, IsGenSpecial B x → ∃ (V : B.X.Opens) (h : V ≤ W), x ∈ V ∧
      (Scheme.Modules.presheaf P.mod).map (homOfLE h).op s = 0) : s = 0 := by
  haveI := P.vb.isQuasicoherent
  haveI := P.vb'.isQuasicoherent
  haveI : P.mod.IsQuasicoherent := QCoh.isQuasicoherent_cokernel P.ψ
  haveI : IsNoetherianRing Γ(B.X, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  haveI : IsIntegrallyClosed Γ(B.X, W) := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hW
  obtain ⟨a, ha, hD⟩ := exists_basicOpen_eq_inf_gen W
  have hbij : Function.Bijective (P.ψ.app (B.X.basicOpen a)) :=
    bijective_app_of_isIso_pullback_ι P.ψ B.gen P.iso (hD.le.trans inf_le_right)
  have hinj : Function.Injective (QCoh.appLinear P.ψ W) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h0 : P.E'.presheaf.map (homOfLE (B.X.basicOpen_le a)).op v = 0 := by
      apply hbij.1
      rw [QCoh.app_res, map_zero]
      change P.E.presheaf.map _ (QCoh.appLinear P.ψ W v) = 0
      rw [hv, map_zero]
    obtain ⟨n, hn⟩ := QCoh.exists_pow_smul_eq_zero P.E' hW a _ rfl v h0
    exact (smul_eq_zero_iff_right (pow_ne_zero n ha)).1 hn
  obtain ⟨v, rfl⟩ := QCoh.surjective_cokernel_π_app P.ψ hW s
  have hker := QCoh.ker_cokernel_π_app P.ψ hW
  have hpow : ∀ t : Γ(B.X, W), (Scheme.Modules.presheaf P.mod).map
      (homOfLE (B.X.basicOpen_le t)).op ((cokernel.π P.ψ).app W v) = 0 →
      ∃ n : ℕ, t ^ n • v ∈ LinearMap.range (QCoh.appLinear P.ψ W) := fun t ht => by
    obtain ⟨n, hn⟩ := QCoh.exists_pow_smul_eq_zero P.mod hW t _ rfl _ ht
    refine ⟨n, ?_⟩
    rw [← hker, LinearMap.mem_ker, map_smul]
    exact hn
  obtain ⟨n, hn⟩ := hpow a (by
    obtain ⟨w, hw⟩ := hbij.2 (P.E.presheaf.map (homOfLE (B.X.basicOpen_le a)).op v)
    refine (QCoh.app_res (cokernel.π P.ψ) (B.X.basicOpen_le a) v).symm.trans ?_
    rw [← hw, QCoh.app_app, cokernel.condition]
    rfl)
  have hv : v ∈ LinearMap.range (QCoh.appLinear P.ψ W) := by
    refine mem_range_of_forall_height_eq_one_of_projective _ hinj (pow_ne_zero n ha) hn
      fun q hqp hq haq => ?_
    have hx : hW.fromSpec ⟨q, hqp⟩ ∈ W := by
      have : hW.fromSpec ⟨q, hqp⟩ ∈ Set.range hW.fromSpec := ⟨_, rfl⟩
      rwa [hW.range_fromSpec] at this
    obtain ⟨V, hVW, hxV, hV⟩ := hs _ hx
      (isGenSpecial_fromSpec hW ha hD ⟨q, hqp⟩ hq (hqp.mem_of_pow_mem n haq))
    obtain ⟨t, htV, hxt⟩ := hW.exists_basicOpen_le ⟨_, hxV⟩ hx
    have htq : t ∉ q := by
      have : (⟨q, hqp⟩ : PrimeSpectrum Γ(B.X, W)) ∈ hW.fromSpec ⁻¹ᵁ B.X.basicOpen t := hxt
      rw [hW.fromSpec_preimage_basicOpen] at this
      exact this
    obtain ⟨m, hm⟩ := hpow t (by
      have := congrArg ((Scheme.Modules.presheaf P.mod).map (homOfLE htV).op) hV
      rw [map_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp] at this
      exact this)
    exact ⟨t ^ m, fun h => htq (hqp.mem_of_pow_mem m h), hm⟩
  rw [← hker] at hv
  exact hv
end GlobalTheory.FrobFilt
