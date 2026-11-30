-- Prove2me | solution 1 for GlobalTheory.DedekindExt.exists_of_locally
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:12:51.286319+00:00
-- url     : https://prove2.me/submissions/3d031d9d-f201-44dd-a048-3cd001434c59

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_9b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemiAbelianHomExtensionUnique
import Theorems.hex_75.hex_a7.Thm_GlobalTheory_ExtUnique_hom_ext_of_dominant
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory GlobalTheory.DedekindExt
variable {X X' Y S : Scheme.{0}}
namespace GlobalTheory.DedekindExt
theorem _root_.solution {U : Scheme.{0}} {j : U ⟶ S} [QuasiCompact j] [IsSchemeTheoreticallyDominant j]
    {φ : X' ⟶ X} {p : X' ⟶ U} {f : X' ⟶ Y} (sX : X ⟶ S) [Flat sX] (sY : Y ⟶ S) [IsSeparated sY]
    (hp : IsPullback φ p sX j)
    (h : ∀ x : X, ∃ (W : Scheme.{0}) (i : W ⟶ X) (_ : IsOpenImmersion i) (g' : W ⟶ Y),
      x ∈ Set.range i ∧ g' ≫ sY = i ≫ sX ∧ Agree φ f i g') :
    ∃ F : X ⟶ Y, F ≫ sY = sX ∧ φ ≫ F = f := by
  choose W i hι g hx hg ha using h
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers X W i (fun x => ⟨x, hx x⟩)
  have : QuasiCompact φ := MorphismProperty.of_isPullback hp.flip ‹_›
  have : IsSchemeTheoreticallyDominant φ := .of_isPullback hp.flip
  have hc : ∀ x y, pullback.fst (i x) (i y) ≫ g x = pullback.snd (i x) (i y) ≫ g y := by
    intro x y
    let q := pullback.fst (i x) (i y) ≫ i x
    have : IsSchemeTheoreticallyDominant (pullback.fst q φ) :=
      .of_isPullback (IsPullback.of_hasPullback q φ).flip
    refine ExtUnique.hom_ext_of_dominant sY ?_ (pullback.fst q φ) ?_
    · rw [Category.assoc, Category.assoc, hg, hg, pullback.condition_assoc]
    · rw [← Category.assoc, ← Category.assoc]
      refine (ha x _ _ (pullback.snd q φ) ?_).trans (ha y _ _ (pullback.snd q φ) ?_).symm
      · rw [Category.assoc]; exact pullback.condition
      · rw [Category.assoc, ← pullback.condition]; exact pullback.condition
  have hF : ∀ x, i x ≫ 𝒰.glueMorphisms g hc = g x := fun x => 𝒰.ι_glueMorphisms g hc x
  refine ⟨𝒰.glueMorphisms g hc, 𝒰.hom_ext _ _ fun x : X => ?_,
    Scheme.Cover.hom_ext (𝒰.pullback₁ φ) _ _ fun x : X => ?_⟩
  · change i x ≫ _ = i x ≫ _
    rw [← Category.assoc, hF, hg]
  · change pullback.fst φ (i x) ≫ _ = pullback.fst φ (i x) ≫ _
    rw [pullback.condition_assoc, hF]
    exact ha x _ _ _ pullback.condition.symm
end GlobalTheory.DedekindExt
