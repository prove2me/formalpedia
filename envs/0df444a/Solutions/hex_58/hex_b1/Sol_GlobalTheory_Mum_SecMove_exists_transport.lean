-- Prove2me | solution 1 for GlobalTheory.Mum.SecMove.exists_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:51:05.607603+00:00
-- url     : https://prove2.me/submissions/1a05600a-24a6-4c50-9bab-24e2a8446437

import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_50.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitTransport
import Theorems.hex_f6.hex_79.Thm_GlobalTheory_Mum_SecMove_Intertwine_symm
import Theorems.hex_07.hex_2a.Thm_GlobalTheory_Mum_SecMove_mem_one
import Theorems.hex_c6.hex_83.Thm_GlobalTheory_Mum_SecMove_exists_move
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_bb.Thm_GlobalTheory_AbPartSym_exists_move
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_12.hex_72.Thm_GlobalTheory_ArtinKernel_exists_chart
import Theorems.hex_b1.hex_e1.Thm_GlobalTheory_ChartBaseChange_exists_move
import Theorems.hex_55.hex_b8.Thm_GlobalTheory_DenseFibreIso_exists_chart
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_08.hex_8e.Thm_GlobalTheory_Ex_AbPartCube_exists_move
import Theorems.hex_9a.hex_cc.Thm_GlobalTheory_FamIntAt_exists_move
import Theorems.hex_fe.hex_6b.Thm_GlobalTheory_FieldBaseChange_exists_move
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_28.hex_24.Thm_GlobalTheory_FrameMove_exists_move
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_HolSecAlg_exists_chart
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6b.hex_d0.Thm_GlobalTheory_MatchCoord_MeetsOpens_fn_ext
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_4b.hex_11.Thm_GlobalTheory_PowUnif_exists_chart
import Theorems.hex_03.hex_22.Thm_GlobalTheory_PrimeUnif_exists_move
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_08.hex_5a.Thm_GlobalTheory_RigidGeneric_exists_move
import Theorems.hex_e7.hex_d1.Thm_GlobalTheory_RootConst_exists_chart
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_1c.hex_ca.Thm_GlobalTheory_SS_FinUnion_exists_move
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_6f.hex_4b.Thm_GlobalTheory_SS_WeakNeronEx_exists_chart
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_ab.hex_7c.Thm_GlobalTheory_SectionAut_mem_one
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_3b.hex_c4.Thm_GlobalTheory_SelfCube_exists_chart
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_66.hex_9e.Thm_GlobalTheory_ThetaModelGroup_exists_chart
import Theorems.hex_25.hex_fa.Thm_GlobalTheory_TorsFrameInt_exists_move
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_TorusCube_HasVal_inv
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_ce.hex_72.Thm_GlobalTheory_ZH_LocThetaConv_mem_one
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_60.hex_09.Thm_GlobalTheory_ZH_ToImm_exists_chart
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_14.hex_87.Thm_GlobalTheory_ZM_CoordChart_exists_chart
import Theorems.hex_64.hex_c0.Thm_GlobalTheory_ZM_LocalCoord_exists_chart
import Theorems.hex_bb.hex_20.Thm_GlobalTheory_ZM_OpenFamily_exists_chart
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_13.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_add
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b9.hex_fe.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open TopologicalSpace
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.SecMove
variable {X X' B : Scheme.{0}} {L : LB X} {L' : LB X'} {I : Type}
namespace GlobalTheory.Mum.SecMove
theorem _root_.solution (hL : L.IsLB) (hL' : L'.IsLB) {Y : Scheme.{0}} (f : B ⟶ Y) [IsIso f] {φ : Y ⟶ X} {φ' : B ⟶ X'}
    {pj : I → L.ι} {pk : I → L'.ι} {V : I → B.Opens} {u : ∀ i, Γ(B, V i)ˣ} (H : Intertwine L L' (f ≫ φ) φ' pj pk V u)
    (cov : ∀ b j k, φ (f b) ∈ L.U j → φ' b ∈ L'.U k → ∃ i, pj i = j ∧ pk i = k ∧ b ∈ V i) (N : ℕ) :
    ∃ Tr : SecK L' φ' N → SecK L φ N, Function.Bijective Tr ∧
      (∀ σ σ' σ'' : SecK L' φ' N, (∀ i, σ''.f i = σ.f i + σ'.f i) → ∀ i, (Tr σ'').f i = (Tr σ).f i + (Tr σ').f i) ∧
      (∀ (e : Γ(Y, ⊤)) (σ σ' : SecK L' φ' N),
        (∀ i, σ'.f i = (B.presheaf.map (homOfLE le_top).op).hom (f.appTop.hom e) * σ.f i) →
        ∀ i, (Tr σ').f i = (Y.presheaf.map (homOfLE le_top).op).hom e * (Tr σ).f i) ∧
      ∀ (σ : SecK L' φ' N) (Z : Scheme.{0}) (r : Z ⟶ B) (z : Z) i, r z ∈ V i →
        gs (r ≫ f) z (LB.wchart L (fun _ : Fin 1 => φ) (fun _ => pj i)) ((Tr σ).f (fun _ => pj i)) =
          (gm r z (V i) (u i) ^ N).val * gs r z (LB.wchart L' (fun _ : Fin 1 => φ') (fun _ => pk i)) (σ.f (fun _ => pk i)) := by
  have cov₀ : ∀ b, ∃ i, b ∈ V i := fun b => by
    obtain ⟨j, hj⟩ := exists_chart hL (φ (f b))
    obtain ⟨k, hk⟩ := exists_chart hL' (φ' b)
    obtain ⟨i, -, -, hi⟩ := cov b j k hj hk
    exact ⟨i, hi⟩
  have fi : ∀ b : B, (inv f) (f b) = b := fun b => congrArg (fun q => q b) (IsIso.hom_inv_id f)
  have fi' : ∀ y : Y, f ((inv f) y) = y := fun b => congrArg (fun q => q b) (IsIso.inv_hom_id f)
  choose Tr hT using fun σ : SecK L' φ' N => exists_move hL H cov₀ (inv f) (inv f) (ψ := φ) (ψ' := φ')
    (IsIso.inv_hom_id_assoc f φ) rfl N σ
  have hT' : ∀ (σ : SecK L' φ' N) (Z : Scheme.{0}) (r : Z ⟶ B) (z : Z) i, r z ∈ V i →
        gs (r ≫ f) z (LB.wchart L (fun _ : Fin 1 => φ) (fun _ => pj i)) ((Tr σ).f (fun _ => pj i)) =
          (gm r z (V i) (u i) ^ N).val * gs r z (LB.wchart L' (fun _ : Fin 1 => φ') (fun _ => pk i)) (σ.f (fun _ => pk i)) := by
    intro σ Z r z i hi
    have := hT σ Z (r ≫ f) z i (by show (inv f) (f (r z)) ∈ V i; rw [fi]; exact hi)
    rwa [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at this
  have ext : ∀ (J : Fin 1 → L.ι) (s t : Γ(Y, LB.wchart L (fun _ : Fin 1 => φ) J)),
      (∀ (y : Y) i, (fun _ => pj i) = J → (inv f) y ∈ V i → gs (inv f ≫ f) y _ s = gs (inv f ≫ f) y _ t) → s = t := by
    intro J s t h
    refine fn_ext fun y hy => ?_
    obtain ⟨k, hk⟩ := exists_chart hL' (φ' (inv f y))
    obtain ⟨i, e, -, hi⟩ := cov (inv f y) (J 0) k (by rw [fi']; exact mem_one.1 hy) hk
    have := h y i (funext fun a => by rw [e, Subsingleton.elim a 0]) hi
    rwa [IsIso.inv_hom_id] at this
  have m₁ : ∀ i (y : Y), (inv f) y ∈ V i → (inv f ≫ f) y ∈ LB.wchart L (fun _ : Fin 1 => φ) (fun _ => pj i) :=
    fun i y hy => mem_one.2 (H.1 i _ hy).1
  have m₂ : ∀ i (b : B), b ∈ V i → b ∈ LB.wchart L' (fun _ : Fin 1 => φ') (fun _ => pk i) :=
    fun i y hy => mem_one.2 (H.1 i _ hy).2
  have sx : ∀ {T : Scheme.{0}} {M : LB T} (s t : LB.Sec M), s.f = t.f → s = t := by
    rintro T M ⟨s, _⟩ ⟨t, _⟩ h
    cases h; rfl
  refine ⟨Tr, ⟨fun σ σ' e => sx _ _ (funext fun J => fn_ext fun b hb => ?_), fun τ => ?_⟩,
    fun σ σ' σ'' h J => ext J _ _ ?_, fun e σ σ' h J => ext J _ _ ?_, hT'⟩
  · obtain ⟨j, hj⟩ := exists_chart hL (φ (f b))
    obtain ⟨i, -, ek, hi⟩ := cov b j (J 0) hj (mem_one.1 hb)
    obtain rfl : (fun _ => pk i) = J := funext fun a => by rw [ek, Subsingleton.elim a 0]
    have h₁ := hT' σ _ (𝟙 B) b i hi
    rw [e, hT' σ' _ (𝟙 B) b i hi] at h₁
    exact ((Units.mul_right_inj _).1 h₁).symm
  · obtain ⟨σ, hσ⟩ := exists_move hL' H.symm cov₀ (𝟙 B) f (ψ := φ') (ψ' := φ) (Category.id_comp _)
      (Category.id_comp _) N τ
    refine ⟨σ, sx _ _ (funext fun J => ext J _ _ ?_)⟩
    rintro y i rfl hi
    refine (hT' σ _ (inv f) y i hi).trans ?_
    rw [hσ _ (inv f) y i hi, Category.comp_id, map_inv, inv_pow, Units.mul_inv_cancel_left]
  · rintro y i rfl hi
    refine (hT' σ'' _ (inv f) y i hi).trans (Eq.trans ?_ (gs_add _ y _ (m₁ i y hi) _ _).symm)
    rw [hT' σ _ (inv f) y i hi, hT' σ' _ (inv f) y i hi, ← mul_add]
    exact congrArg _ ((congrArg _ (h _)).trans (gs_add _ y _ (m₂ i _ hi) _ _))
  · rintro y i rfl hi
    refine (hT' σ' _ (inv f) y i hi).trans (Eq.trans ?_ (gs_mul _ y _ (m₁ i y hi) _ _).symm)
    rw [hT' σ _ (inv f) y i hi, mul_left_comm]
    refine congrArg _ ((congrArg _ (h _)).trans ((gs_mul _ y _ (m₂ i _ hi) _ _).trans (congrArg₂ (· * ·) ?_ rfl)))
    exact (gs_res _ y _ (m₂ i _ hi) _).trans ((gs_pull (inv f) f y ⊤ trivial e).trans (gs_res _ y _ (m₁ i y hi) _).symm)
end GlobalTheory.Mum.SecMove
