-- Prove2me | solution 1 for GlobalTheory.GroupBplus.Rigid.exists_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T21:50:11.019614+00:00
-- url     : https://prove2.me/submissions/6c71c31b-99b1-4e74-ac06-27ce22ad1cc1

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomCompEq
import Definitions.hex_c9.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowFlatLocallyQuasiFinite
import Definitions.hex_4b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleExtensionUniqueness
import Theorems.hex_15.hex_45.Thm_GlobalTheory_GroupBplus_Rigid_range_subset_of_local
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_fc.hex_8e.Thm_GlobalTheory_AdeleBaseChange_map_surjective
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_2d.hex_04.Thm_GlobalTheory_AugCot_map_surjective
import Theorems.hex_29.hex_f5.Thm_GlobalTheory_CartierDual_map_injective
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_4f.hex_46.Thm_GlobalTheory_CoordAdd_toUnit_left
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_2b.hex_1b.Thm_GlobalTheory_FrameMove_comp_pow
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_e6.hex_47.Thm_GlobalTheory_HTLat_Tate_map_injective
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_44.hex_c9.Thm_GlobalTheory_ProjVar_CxExt_map_injective
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_c7.hex_35.Thm_GlobalTheory_SemiAbMulFlat_flat_and_locallyQuasiFinite_pow
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_93.hex_3d.Thm_GlobalTheory_ZH_LabelKernel_toUnit_left
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_08.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_toUnit_left
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
open CategoryTheory Limits AlgebraicGeometry NumberField MonObj WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Rigid
namespace GlobalTheory.GroupBplus.Rigid
theorem _root_.solution {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] (hG : IsSemiAbelian G) {N : ℕ}
    (hN : N ≠ 0) (B : Type) [CommRing B] [IsLocalRing B] [Algebra R B] (z : Tors G N B) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra R D) (_ : Module.Flat R D) (w : Tors G N D) (φ : D →ₐ[R] B),
      z.1 = spOver φ ≫ w.1 := by
  have hf := (GlobalTheory.SemiAbMulFlat.flat_and_locallyQuasiFinite_pow _ G hG N hN).1
  let ml := ((𝟙 G) ^ N : G ⟶ G).left
  let η₀ : Sp R ⟶ G.left := (η[G]).left
  let P := pullback ml η₀
  have key : ∀ (Y : Over (Sp R)) (y : Y ⟶ G), y ^ N = 1 ↔ y.left ≫ ml = Y.hom ≫ η₀ := fun Y y => by
    have h1 : y ^ N = y ≫ (𝟙 G) ^ N := by rw [MonObj.comp_pow, Category.comp_id]
    rw [h1, Over.OverMorphism.ext_iff]
    have h2 : (1 : Y ⟶ G).left = Y.hom ≫ η₀ := by
      rw [Hom.one_def, Over.comp_left, Over.toUnit_left]
    rw [h2]
    rfl
  let l : Sp B ⟶ P := pullback.lift z.1.left (spMap (algebraMap R B)) ((key _ _).1 z.2)
  obtain ⟨_, ⟨W, hW, rfl⟩, hx, -⟩ := P.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (l (IsLocalRing.closedPoint B))) isOpen_univ
  have hW : IsAffineOpen W := hW
  have hr : Set.range l ⊆ Set.range hW.fromSpec := by
    rw [hW.range_fromSpec]; exact range_subset_of_local l W hx
  let k : Sp B ⟶ Spec Γ(P, W) := IsOpenImmersion.lift hW.fromSpec l hr
  have hk : k ≫ hW.fromSpec = l := IsOpenImmersion.lift_fac _ _ _
  let q : Spec Γ(P, W) ⟶ Sp R := hW.fromSpec ≫ pullback.snd ml η₀
  have hq : Flat q := inferInstance
  obtain ⟨a, ha⟩ := Spec.map_surjective q
  obtain ⟨c, hc⟩ := Spec.map_surjective k
  letI : Algebra R Γ(P, W) := a.hom.toAlgebra
  have hfl : Module.Flat R Γ(P, W) := by
    rw [← ha, Flat.SpecMap_iff] at hq
    exact hq
  have hac : a ≫ c = CommRingCat.ofHom (algebraMap R B) := Spec.map_injective (by
    rw [Spec.map_comp, ha, hc, ← Category.assoc, hk]
    exact pullback.lift_snd _ _ _)
  have hη : η₀ ≫ G.hom = 𝟙 _ := Over.w η[G]
  have hml : ml ≫ G.hom = G.hom := Over.w _
  have hw : (hW.fromSpec ≫ pullback.fst ml η₀) ≫ G.hom = spMap (algebraMap R Γ(P, W)) := by
    rw [← hml, Category.assoc, pullback.condition_assoc, hη, Category.comp_id]
    exact ha.symm
  refine ⟨Γ(P, W), inferInstance, inferInstance, hfl, ⟨Over.homMk (hW.fromSpec ≫ pullback.fst ml η₀) hw, (key _ _).2 ?_⟩,
    { c.hom with commutes' := fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hac) r }, ?_⟩
  · change (hW.fromSpec ≫ pullback.fst ml η₀) ≫ ml = Spec.map a ≫ η₀
    rw [ha, Category.assoc, pullback.condition, Category.assoc]
  · refine Over.OverMorphism.ext ?_
    change z.1.left = Spec.map c ≫ hW.fromSpec ≫ pullback.fst ml η₀
    rw [hc, ← Category.assoc, hk]
    exact (pullback.lift_fst _ _ _).symm
end GlobalTheory.GroupBplus.Rigid
