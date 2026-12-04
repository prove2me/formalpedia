-- Prove2me | solution 1 for GlobalTheory.LevelRaise.exists_obj_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:49:25.731+00:00
-- url     : https://prove2.me/submissions/b3f435e7-cc1c-4294-9309-282e2407dd2f

import Mathlib
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecMulMapEqZero
import Definitions.hex_61.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsEqNsmul
import Definitions.hex_05.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPatOfObj
import Definitions.hex_43.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TorsionRationalOverFiniteExtensionLevelStructure
import Definitions.hex_42.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushInvertibleIffOfIsReduced
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_f5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelExistsAfterBaseChange
import Theorems.hex_13.hex_c1.Thm_GlobalTheory_LevelRaise_exists_field
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_e8.hex_6a.Thm_GlobalTheory_CM_RationalTorsion_exists_obj
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_e4.hex_23.Thm_GlobalTheory_TorsionRat_sp_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_fa.hex_44.Thm_P2M_GlobalTheory_ObjPull_toUnit_left__451ae05f1437
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a8.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sab
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare
open GlobalTheory GlobalTheory.LevelRaise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {B : Type} [CommRing B] {b : Base l B} {S : Scheme.{0}} {s : S ⟶ Sp B}
namespace GlobalTheory.LevelRaise
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l l₂ : Level H) (c₂ : Coeff l₂) (k : Type) [Field k] [NumberField k] (s : Sp k ⟶ Sp (KA l)) (o : Obj D l (baseKA l) s), 1 ≤ D.p + D.q → l₂.A = 1 → ∃ (k' : Type) (_ : Field k') (_ : NumberField k') (i : k →+* k') (j₂ : c₂.F →+* k') (o₂ : Obj D l₂ (baseKA l₂) (spMap j₂ ≫ spMap (IntermediateField.inclusion c₂.le).toRingHom)), Nonempty (SABMap o₂.t o.t (spMap i)) := by
  intro E _ _ _ H D l l₂ c₂ k _ _ s o _ hA
  obtain ⟨b₀, rfl⟩ : ∃ ν : KA l →+* k, s = spMap ν := ⟨(Spec.preimage s).hom, (Spec.map_preimage s).symm⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : k →+* ℂ, ∀ a, σ (b₀ a) = a := by
    letI : Algebra (KA l) k := b₀.toAlgebra
    haveI : Algebra.IsAlgebraic (KA l) k := Algebra.IsAlgebraic.tower_top (K := ℚ) (KA l)
    let τ : k →ₐ[KA l] ℂ := IsAlgClosed.lift
    exact ⟨τ, fun a => τ.commutes a⟩
  have hM : 0 < l₂.M' := Nat.lcm_pos (lt_of_lt_of_le (by norm_num) l₂.three_le) l₂.A_pos
  haveI := c₂.fin
  obtain ⟨L, _, _, i, j, σ', hi, hj, hrat⟩ := exists_field o hM σ c₂.F
  obtain ⟨t', ⟨m⟩⟩ := exists_sab (spMap i) o.t
  let o' := ModelCompare.objOfSABMap o m
  let T : PAT H (Sp L) := ⟨t', ObjDim.isAbelianScheme o', _, ObjDim.smoothOfRelativeDimension o', ObjDim.sym,
    o'.ample, o'.ktriv⟩
  let j' : KA l₂ →+* L := j.comp (IntermediateField.inclusion c₂.le).toRingHom
  have hρ : j' (baseKA l₂).ρ = i (b₀ (baseKA l).ρ) := σ'.injective (by
    rw [← RingHom.comp_apply σ' i, hi, hσ]
    exact hj _)
  have hs : ∀ {k₁ : Type} [Field k₁] (β : L →+* k₁),
      spMap β ≫ spMap i ≫ spMap b₀ = spMap (β.comp (i.comp b₀)) := fun β => by
    rw [TorsionRat.sp_comp, TorsionRat.sp_comp]
  obtain ⟨-, I, -⟩ := o'.geom ℂ (spMap σ') _ (hs σ')
  obtain ⟨o₂, ho₂⟩ := RationalTorsion.exists_obj abelianSchemeLaws_all.1 E H D l₂ (KA l₂) (baseKA l₂) L j' σ' T I
    (fun k₁ _ _ β _ => by
      rw [hρ]
      exact (o'.geom k₁ (spMap β) _ (hs β)).1)
    (by
      have h1 := I.ζ_prim 1 one_pos
      have h2 := (baseKA l₂).ζ_prim
      rw [hA] at h2 ⊢
      rw [IsPrimitiveRoot.one_right_iff] at h1 h2
      rw [h1, h2, map_one, map_one, Units.val_one])
    (fun x hx => by
      obtain ⟨q, hq, hq'⟩ := hrat (ObjPull.pushEquiv m.cart (Over.mk (spMap σ')) x) (by rw [← map_pow, hx, map_one])
      refine ⟨Over.homMk (m.cart.1.lift q (𝟙 _) (hq.trans (Category.id_comp _).symm)) (m.cart.1.lift_snd _ _ _), ?_⟩
      apply Over.OverMorphism.ext
      apply m.cart.1.hom_ext
      · rw [Over.comp_left, ObjPull.toUnit_left', Category.assoc]
        exact (congrArg (spMap σ' ≫ ·) (m.cart.1.lift_fst _ _ _)).trans hq'
      · rw [Over.w, Over.w])
  refine ⟨L, inferInstance, inferInstance, i, j, ?_⟩
  rw [TorsionRat.sp_comp]
  exact ⟨o₂, ho₂ ▸ ⟨m⟩⟩
end GlobalTheory.LevelRaise
