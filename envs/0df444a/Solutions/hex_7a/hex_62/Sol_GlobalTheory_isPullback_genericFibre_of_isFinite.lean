-- Prove2me | solution 1 for GlobalTheory.isPullback_genericFibre_of_isFinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:28:39.600334+00:00
-- url     : https://prove2.me/submissions/56abb974-a619-4649-b5ad-8ddb3507c55f

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_ba.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueLiftOfDensePart
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_22.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModelFiniteOverModuliModelDescends
import Theorems.hex_9c.hex_8a.Thm_GlobalTheory_isNormalScheme_genericFibre
import Theorems.hex_00.hex_93.Thm_GlobalTheory_isIso_of_isFinite_of_common_dense_open
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_forall_isDomain_and_isIntegrallyClosed_stalk_of_smooth
import Theorems.hex_34.hex_c5.Thm_GlobalTheory_isDominant_pullback_fst_of_isOpenMap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {O₀ O K F : Type} [CommRing O₀] [CommRing O] [Field K]
    [Field F] (β₀ : O₀ →+* K) (β : O →+* F) (b : O₀ →+* O) (i : K →+* F)
    (h₀ : @IsFractionRing O₀ _ K _ β₀.toAlgebra) (h : @IsFractionRing O _ F _ β.toAlgebra)
    (hb : β.comp b = i.comp β₀) [Smooth (spMap i)]
    {X Y U : Scheme.{0}} [GlobalTheory.IsNormalScheme X] [GlobalTheory.IsNormalScheme Y]
    (sX : X ⟶ Sp O₀) [LocallyOfFiniteType sX] (sY : Y ⟶ Sp O) (sU : U ⟶ Sp K)
    (π : Y ⟶ X) (w : π ≫ sX = sY ≫ spMap b) [IsFinite (pullback.lift π sY w)]
    (jX : U ⟶ pullback sX (spMap β₀)) [IsOpenImmersion jX] [IsDominant jX]
    (hjX : jX ≫ pullback.snd _ _ = sU)
    (jY : pullback sU (spMap i) ⟶ pullback sY (spMap β)) [IsDominant jY]
    (hjY : jY ≫ pullback.snd _ _ = pullback.snd _ _)
    (e : pullback sY (spMap β) ⟶ pullback sX (spMap β₀))
    (he₁ : e ≫ pullback.fst _ _ = pullback.fst _ _ ≫ π)
    (he₂ : e ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap i)
    (hj : jY ≫ e = pullback.fst _ _ ≫ jX) :
    IsPullback e (pullback.snd _ _) (pullback.snd sX (spMap β₀)) (spMap i) := by
  have hXK : GlobalTheory.IsNormalScheme (pullback sX (spMap β₀)) := isNormalScheme_genericFibre β₀ h₀ sX
  have hYF : GlobalTheory.IsNormalScheme (pullback sY (spMap β)) := isNormalScheme_genericFibre β h sY

  have hspec : spMap i ≫ spMap β₀ = spMap β ≫ spMap b := by
    change Spec.map (CommRingCat.ofHom i) ≫ Spec.map (CommRingCat.ofHom β₀) =
      Spec.map (CommRingCat.ofHom β) ≫ Spec.map (CommRingCat.ofHom b)
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hb]

  obtain ⟨g, hg₁, hg₂⟩ : ∃ g : pullback sY (spMap β) ⟶
      pullback (pullback.snd sX (spMap β₀)) (spMap i),
      g ≫ pullback.fst _ _ = e ∧ g ≫ pullback.snd _ _ = pullback.snd _ _ :=
    ⟨pullback.lift e (pullback.snd _ _) he₂, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

  obtain ⟨r, hr₁, hr₂⟩ : ∃ r : pullback (pullback.snd sX (spMap β₀)) (spMap i) ⟶ pullback sX (spMap b),
      r ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ ∧
      r ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap β := by
    refine ⟨pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ≫ spMap β) ?_,
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc,
      hspec, Category.assoc]

  have outer := (IsPullback.of_hasPullback (pullback.snd sX (spMap β₀)) (spMap i)).paste_horiz
    (IsPullback.of_hasPullback sX (spMap β₀))
  have sq₁ : IsPullback (pullback.snd _ _) r (spMap β) (pullback.snd sX (spMap b)) := by
    refine IsPullback.of_bot (v₂₁ := pullback.fst sX (spMap b)) (v₂₂ := spMap b) (h₃₁ := sX) ?_
      hr₂.symm (IsPullback.of_hasPullback sX (spMap b)).flip
    rw [hr₁, ← hspec]
    exact outer.flip

  have sq₂ : IsPullback g (pullback.fst sY (spMap β)) r (pullback.lift π sY w) := by
    refine IsPullback.of_right ?_ ?_ sq₁
    · rw [hg₂, pullback.lift_snd]
      exact (IsPullback.of_hasPullback sY (spMap β)).flip
    · apply pullback.hom_ext
      · rw [Category.assoc, hr₁, ← Category.assoc, hg₁, he₁, Category.assoc, pullback.lift_fst]
      · rw [Category.assoc, hr₂, ← Category.assoc, hg₂, Category.assoc, pullback.lift_snd,
          pullback.condition]
  have hgfin : IsFinite g :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsFinite) sq₂.flip inferInstance

  obtain ⟨m, hm₁, hm₂⟩ : ∃ m : pullback sU (spMap i) ⟶ pullback (pullback.snd sX (spMap β₀)) (spMap i),
      m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ jX ∧ m ≫ pullback.snd _ _ = pullback.snd _ _ := by
    refine ⟨pullback.lift (pullback.fst _ _ ≫ jX) (pullback.snd _ _) ?_,
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    rw [Category.assoc, hjX, pullback.condition]
  have hjm : jY ≫ g = m := by
    apply pullback.hom_ext
    · rw [Category.assoc, hg₁, hj, hm₁]
    · rw [Category.assoc, hg₂, hjY, hm₂]
  have sq₃ : IsPullback m (pullback.fst sU (spMap i)) (pullback.fst _ _) jX := by
    refine IsPullback.of_right ?_ hm₁ (IsPullback.of_hasPullback (pullback.snd sX (spMap β₀)) (spMap i)).flip
    rw [hm₂, hjX]
    exact (IsPullback.of_hasPullback sU (spMap i)).flip
  have hmo : IsOpenImmersion m :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion) sq₃.flip inferInstance
  have : UniversallyOpen (pullback.fst (pullback.snd sX (spMap β₀)) (spMap i)) :=
    UniversallyOpen.of_flat _
  have hmd : IsDominant m := by
    have := GlobalTheory.isDominant_pullback_fst_of_isOpenMap jX
      (pullback.fst (pullback.snd sX (spMap β₀)) (spMap i)) (Scheme.Hom.isOpenMap _)
    rw [← sq₃.isoPullback_hom_fst]
    infer_instance

  have hPn : GlobalTheory.IsNormalScheme (pullback (pullback.snd sX (spMap β₀)) (spMap i)) :=
    ⟨fun x => (GlobalTheory.forall_isDomain_and_isIntegrallyClosed_stalk_of_smooth (pullback.fst _ _)
        (fun y => ⟨hXK.isDomain_stalk y, hXK.isIntegrallyClosed_stalk y⟩) x).1,
      fun x => (GlobalTheory.forall_isDomain_and_isIntegrallyClosed_stalk_of_smooth (pullback.fst _ _)
        (fun y => ⟨hXK.isDomain_stalk y, hXK.isIntegrallyClosed_stalk y⟩) x).2⟩
  have : IsReduced (pullback sY (spMap β)) := by
    have : ∀ x, _root_.IsReduced ((pullback sY (spMap β)).presheaf.stalk x) :=
      fun x => by have := hYF.isDomain_stalk x; infer_instance
    exact isReduced_of_isReduced_stalk _
  have : IsOpenImmersion (jY ≫ g) := hjm ▸ hmo
  have : IsDominant (jY ≫ g) := hjm ▸ hmd
  have hgi : IsIso g := isIso_of_isFinite_of_common_dense_open jY g
  exact IsPullback.of_iso_pullback ⟨he₂⟩ (asIso g) hg₁ hg₂
end GlobalTheory
