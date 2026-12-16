-- Prove2me | solution 1 for GlobalTheory.LvCover.side_goodMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:33:39.051439+00:00
-- url     : https://prove2.me/submissions/dd53fd32-d80b-4934-9e0e-5c5b42809f8f

import Mathlib
import Definitions.hex_78.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalCoeffF
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Definitions.hex_fe.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodMapSideCover
import Theorems.hex_39.hex_d6.Thm_GlobalTheory_LvCover_reM_reM
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_LevelCover_sab_cancel
import Theorems.hex_13.hex_2c.Thm_GlobalTheory_LevelCover_sab_comp
import Theorems.hex_a3.hex_4e.Thm_GlobalTheory_LevelCover_spMap_inclusion_self
import Theorems.hex_7c.hex_88.Thm_GlobalTheory_LevelQuotRep_obj_cancel
import Theorems.hex_f7.hex_e2.Thm_GlobalTheory_LevelQuotRep_obj_comp
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_92.hex_0f.Thm_GlobalTheory_LvCover_M_dvd_top
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_5d.hex_0c.Thm_GlobalTheory_SS_Model_le_refl
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_53.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isReduced_of_smooth
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LvCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.LvCover
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l₁ l₂ : Level H)
    (Xo : Moduli D (GlobalTheory.LvCover.top l₁ l₂)) (Xs : Moduli D (GlobalTheory.LvCover.side l₁ l₂)) (c₁ : Coeff l₁) (c₂ : Coeff l₂)
    (Y : GlobalTheory.TorRef.GMod Xo (GlobalTheory.LvCover.coeffTop c₁ c₂)) (Ys : GlobalTheory.TorRef.GMod Xs (GlobalTheory.LvCover.coeffSide c₁ c₂)),
    ∃ r, GlobalTheory.LvCover.GoodMap (le_refl (GlobalTheory.LvCover.coeffF c₁ c₂)) Y Ys r := by
  intro E _ _ _ H D l₁ l₂ Xo Xs c₁ c₂ Y Ys
  have : IsReduced Xo.X := by
    have := Xo.smooth
    have : Smooth Xo.s := SmoothOfRelativeDimension.smooth D.dim _
    exact isReduced_of_smooth Xo.s
  have : IsReduced Xs.X := by
    have := Xs.smooth
    have : Smooth Xs.s := SmoothOfRelativeDimension.smooth D.dim _
    exact isReduced_of_smooth Xs.s
  have hζs : (baseKA (side l₁ l₂)).ζ = (baseKA (top l₁ l₂)).ζ ^ ((top l₁ l₂).A / (side l₁ l₂).A) := by
    rw [show (top l₁ l₂).A / (side l₁ l₂).A = 1 from Nat.div_self (top l₁ l₂).A_pos, pow_one]; rfl
  have hζt : (baseKA (top l₁ l₂)).ζ = (baseKA (side l₁ l₂)).ζ ^ ((side l₁ l₂).A / (top l₁ l₂).A) := by
    rw [show (side l₁ l₂).A / (top l₁ l₂).A = 1 from Nat.div_self (top l₁ l₂).A_pos, pow_one]; rfl
  obtain ⟨α, ⟨hα, ⟨mα⟩⟩, -⟩ := Xs.rep Xo.X Xo.s ‹_›
    (reM Xo.univ (l' := side l₁ l₂) (b' := baseKA (side l₁ l₂)) (M_dvd_side l₁ l₂) dvd_rfl rfl hζs)
  obtain ⟨β, ⟨hβ, ⟨mβ⟩⟩, -⟩ := Xo.rep Xs.X Xs.s ‹_›
    (reM Xs.univ (l' := top l₁ l₂) (b' := baseKA (top l₁ l₂)) (M_dvd_top l₁ l₂) dvd_rfl rfl hζt)
  have hαβ : α ≫ β = 𝟙 _ := by
    obtain ⟨f, -, hf⟩ := Xo.rep Xo.X Xo.s ‹_› Xo.univ
    obtain ⟨u⟩ := GlobalTheory.LevelQuotRep.obj_comp (reMap mα (l' := top l₁ l₂) (b' := baseKA (top l₁ l₂)) (b₀' := baseKA (top l₁ l₂)) (M_dvd_top l₁ l₂) dvd_rfl rfl hζt rfl hζt) mβ
    have u' : ObjMap Xo.univ Xo.univ (α ≫ β) := cast (congrArg (fun z => ObjMap z Xo.univ (α ≫ β))
      (reM_reM Xo.univ (l' := side l₁ l₂) (b' := baseKA (side l₁ l₂)) rfl (M_dvd_top l₁ l₂) (M_dvd_side l₁ l₂) dvd_rfl rfl hζs (M_dvd_top l₁ l₂) dvd_rfl rfl hζt)) u
    obtain ⟨v⟩ := GlobalTheory.LevelQuotRep.obj_cancel u' u' (𝟙 _) (Category.id_comp _)
    rw [hf _ ⟨by rw [Category.assoc, hβ]; exact hα, ⟨u'⟩⟩, hf _ ⟨Category.id_comp _, ⟨v⟩⟩]
  have hβα : β ≫ α = 𝟙 _ := by
    obtain ⟨f, -, hf⟩ := Xs.rep Xs.X Xs.s ‹_› Xs.univ
    obtain ⟨u⟩ := GlobalTheory.LevelQuotRep.obj_comp (reMap mβ (l' := side l₁ l₂) (b' := baseKA (side l₁ l₂)) (b₀' := baseKA (side l₁ l₂)) (M_dvd_side l₁ l₂) dvd_rfl rfl hζs rfl hζs) mα
    have u' : ObjMap Xs.univ Xs.univ (β ≫ α) := cast (congrArg (fun z => ObjMap z Xs.univ (β ≫ α))
      (reM_reM Xs.univ (l' := top l₁ l₂) (b' := baseKA (top l₁ l₂)) rfl (M_dvd_side l₁ l₂) (M_dvd_top l₁ l₂) dvd_rfl rfl hζt (M_dvd_side l₁ l₂) dvd_rfl rfl hζs)) u
    obtain ⟨v⟩ := GlobalTheory.LevelQuotRep.obj_cancel u' u' (𝟙 _) (Category.id_comp _)
    rw [hf _ ⟨by rw [Category.assoc, hα]; exact hβ, ⟨u'⟩⟩, hf _ ⟨Category.id_comp _, ⟨v⟩⟩]
  obtain ⟨r, hr1, hr2⟩ : ∃ r : Xo.XF (coeffTop c₁ c₂) ⟶ Xs.XF (coeffSide c₁ c₂),
      r ≫ pullback.fst _ _ = pullback.fst _ _ ≫ α ∧ r ≫ pullback.snd _ _ = pullback.snd _ _ :=
    ⟨pullback.lift (pullback.fst _ _ ≫ α) (pullback.snd _ _) (by rw [Category.assoc, hα]; exact pullback.condition),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨r', hr'1, hr'2⟩ : ∃ r' : Xs.XF (coeffSide c₁ c₂) ⟶ Xo.XF (coeffTop c₁ c₂),
      r' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ β ∧ r' ≫ pullback.snd _ _ = pullback.snd _ _ :=
    ⟨pullback.lift (pullback.fst _ _ ≫ β) (pullback.snd _ _) (by rw [Category.assoc, hβ]; exact pullback.condition),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have : IsIso r := ⟨r', pullback.hom_ext (by rw [Category.assoc, hr'1, ← Category.assoc, hr1, Category.assoc, hαβ,
      Category.comp_id, Category.id_comp]) (by rw [Category.assoc, hr'2]; exact hr2.trans (Category.id_comp _).symm),
    pullback.hom_ext (by rw [Category.assoc, hr1, ← Category.assoc, hr'1, Category.assoc, hβα,
      Category.comp_id, Category.id_comp]) (by rw [Category.assoc, hr2]; exact hr'2.trans (Category.id_comp _).symm)⟩
  obtain ⟨n, -⟩ := GlobalTheory.LevelCover.sab_comp Y.m0.toSABMap mα.toSABMap hr1.symm
  obtain ⟨m', -⟩ := GlobalTheory.LevelCover.sab_cancel Ys.m0.toSABMap n r rfl
  refine ⟨r, ⟨(GlobalTheory.ShFam.TwMap.reflEquiv _ _ _).symm m'⟩, r.surjective, ?_⟩
  exact hr2.trans ((Category.comp_id _).symm.trans (congrArg (fun g => pullback.snd _ _ ≫ g)
    (GlobalTheory.LevelCover.spMap_inclusion_self (le_refl (coeffF c₁ c₂))).symm))
end GlobalTheory.LvCover
