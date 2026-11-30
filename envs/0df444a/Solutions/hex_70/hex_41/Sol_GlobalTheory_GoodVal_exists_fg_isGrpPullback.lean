-- Prove2me | solution 1 for GlobalTheory.GoodVal.exists_fg_isGrpPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:21:12.322538+00:00
-- url     : https://prove2.me/submissions/7e5fb328-6d51-4e67-aa44-d10358666ef4

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_41.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GroupSchemeMorphismDescends
import Definitions.hex_e5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsMonHomIffOfIsGrpPullback
import Definitions.hex_e4.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGrpSchemeDescendsToFgSubring
import Definitions.hex_e8.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomDescendsToFgIntermediateField
import Definitions.hex_ae.hex_52.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetAbelianLocusOfGoodReduction
import Theorems.hex_c1.hex_3b.Thm_GlobalTheory_FieldBaseChange_flat_spMap
import Theorems.hex_ec.hex_ee.Thm_GlobalTheory_FieldBaseChange_isMonHom_iff_of_isGrpPullback
import Theorems.hex_1f.hex_7c.Thm_GlobalTheory_FieldBaseChange_surjective_spMap
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_a9.hex_53.Thm_GlobalTheory_hom_descends_to_fg_intermediateField
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.GoodVal
namespace GlobalTheory.GoodVal
theorem _root_.solution {K C : Type} [Field K] [Field C] [Algebra K C] (A₁ B₁ : Over (Sp K)) [GrpObj A₁]
    [GrpObj B₁] [LocallyOfFiniteType A₁.hom] [QuasiCompact A₁.hom] [IsSeparated A₁.hom] [LocallyOfFiniteType B₁.hom]
    {A : Over (Sp C)} [GrpObj A] {φ : A.left ⟶ A₁.left} {ψ : A.left ⟶ B₁.left}
    (hφ : IsGrpPullback A A₁ (spMap (algebraMap K C)) φ) (hψ : IsGrpPullback A B₁ (spMap (algebraMap K C)) ψ) :
    ∃ (L : IntermediateField K C) (e : (Over.pullback (spMap (algebraMap K L))).obj A₁ ≅
      (Over.pullback (spMap (algebraMap K L))).obj B₁), L.FG ∧ IsMonHom e.hom := by
  obtain ⟨a, ha, ha'⟩ := grpPullback_iso (isGrpPullback_pullback A₁ (spMap (algebraMap K C))) hφ
  obtain ⟨b, hb, hb'⟩ := grpPullback_iso hψ (isGrpPullback_pullback B₁ (spMap (algebraMap K C)))
  obtain ⟨L, f₀, hL, hf₀, hf⟩ := GlobalTheory.hom_descends_to_fg_intermediateField K C A₁ B₁ (a ≪≫ b).hom ‹_› ‹_› ‹_› ‹_›
  have hc : spMap (algebraMap L C) ≫ spMap (algebraMap K L) = spMap (algebraMap K C) := by
    rw [← Spec.map_comp]; rfl
  have := FieldBaseChange.flat_spMap (algebraMap L C)
  have := FieldBaseChange.surjective_spMap (algebraMap L C)
  have key : ∀ (D : Over (Sp K)) [GrpObj D], ∃ i : pullback D.hom (spMap (algebraMap K C)) ⟶
      pullback D.hom (spMap (algebraMap K L)), i ≫ pullback.fst _ _ = pullback.fst _ _ ∧
      i ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap (algebraMap L C) ∧
      IsGrpPullback ((Over.pullback (spMap (algebraMap K C))).obj D) ((Over.pullback (spMap (algebraMap K L))).obj D)
        (spMap (algebraMap L C)) i := fun D _ => by
    have w : pullback.fst D.hom (spMap (algebraMap K C)) ≫ D.hom =
        (pullback.snd _ _ ≫ spMap (algebraMap L C)) ≫ spMap (algebraMap K L) := by
      rw [Category.assoc, hc, pullback.condition]
    exact ⟨pullback.lift _ _ w, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _,
      (isGrpPullback_pullback D _).cancel ((isGrpPullback_pullback D _).congr hc.symm (pullback.lift_fst _ _ w).symm)
        (pullback.lift_snd _ _ _)⟩
  obtain ⟨i, hi₁, hi₂, hi⟩ := key A₁
  obtain ⟨k, hk₁, hk₂, hk⟩ := key B₁
  let g : (Over.pullback (spMap (algebraMap K L))).obj A₁ ⟶ (Over.pullback (spMap (algebraMap K L))).obj B₁ :=
    Over.homMk (pullback.lift f₀ (pullback.snd _ _) (hf₀.trans pullback.condition)) (pullback.lift_snd _ _ _)
  have hg₁ : g.left ≫ pullback.fst B₁.hom (spMap (algebraMap K L)) = f₀ := pullback.lift_fst _ _ _
  have hg : i ≫ g.left = (a ≪≫ b).hom.left ≫ k := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) hg₁).trans ((hf i hi₁ hi₂).trans
        ((congrArg ((a ≪≫ b).hom.left ≫ ·) hk₁.symm).trans (Category.assoc _ _ _).symm)))
    · refine (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (Over.w g)).trans (hi₂.trans ?_))
      refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg ((a ≪≫ b).hom.left ≫ ·) hk₂).trans ?_))
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ spMap (algebraMap L C)) (Over.w (a ≪≫ b).hom))
  have hm : IsMonHom g := (FieldBaseChange.isMonHom_iff_of_isGrpPullback hi hk (a ≪≫ b).hom g hg).1
    (inferInstanceAs (IsMonHom (a.hom ≫ b.hom)))
  have hsq : IsPullback (a ≪≫ b).hom.left i k g.left :=
    IsPullback.of_bot (by rw [Over.w g, Over.w (a ≪≫ b).hom]; exact hi.1) hg hk.1 |>.flip
  have : Flat k := MorphismProperty.of_isPullback (P := @Flat) hk.1.flip ‹_›
  have : Surjective k := MorphismProperty.of_isPullback (P := @Surjective) hk.1.flip ‹_›
  have : QuasiCompact k := MorphismProperty.of_isPullback (P := @QuasiCompact) hk.1.flip inferInstance
  have hq : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0}) k := ⟨⟨‹_›, ‹_›⟩, ‹_›⟩
  have : IsIso g.left := MorphismProperty.of_isPullback_of_descendsAlong (P := .isomorphisms Scheme.{0}) hsq hq
    (inferInstanceAs (IsIso ((Over.forget _).map (a ≪≫ b).hom)))
  have : IsIso ((Over.forget _).map g) := ‹_›
  have : IsIso g := isIso_of_reflects_iso g (Over.forget _)
  exact ⟨L, asIso g, hL, hm⟩
end GlobalTheory.GoodVal
