-- Prove2me | solution 1 for GlobalTheory.FamRep.exists_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:56:04.827165+00:00
-- url     : https://prove2.me/submissions/ddd79fe8-d84b-4c82-8ac1-b85b31273777

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_0b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SurjectiveAppTopPullbackSndOfApp
import Definitions.hex_03.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AppTopSurjective
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_71.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsGrpPullbackOfLoc
import Theorems.hex_ea.hex_7a.Thm_GlobalTheory_FamRep_hom_ext_loc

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
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.FamRep
namespace GlobalTheory.FamRep
theorem _root_.solution {X Y : Scheme.{0}} {I : Type} (U : I → Scheme.{0}) (j : ∀ i, U i ⟶ X) (g : ∀ i, U i ⟶ Y)
    (hj : ∀ i, IsOpenImmersion (j i)) (hc : ∀ p : X, ∃ i, p ∈ Set.range (j i))
    (h : ∀ i i' (y : U i), j i y ∈ Set.range (j i') → ∃ (W : Scheme.{0}) (a : W ⟶ U i) (a' : W ⟶ U i'),
      IsOpenImmersion a ∧ y ∈ Set.range a ∧ a ≫ j i = a' ≫ j i' ∧ a ≫ g i = a' ≫ g i') :
    ∃ G : X ⟶ Y, ∀ i, j i ≫ G = g i := by
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers I U j
    (fun p => by obtain ⟨i, y, hy⟩ := hc p; exact ⟨i, y, hy⟩) hj
  have hg : ∀ i i', pullback.fst (j i) (j i') ≫ g i = pullback.snd (j i) (j i') ≫ g i' := by
    intro i i'
    refine hom_ext_loc fun p => ?_
    obtain ⟨W, a, a', ha, ⟨w, hw⟩, e, e'⟩ := h i i' (pullback.fst (j i) (j i') p)
      ⟨pullback.snd (j i) (j i') p, by rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]⟩
    have := hj i'
    have h1 : pullback.lift a a' e ≫ pullback.fst (j i) (j i') = a := pullback.lift_fst _ _ _
    have : IsOpenImmersion (pullback.lift a a' e ≫ pullback.fst (j i) (j i')) := by rw [h1]; exact ha
    refine ⟨W, pullback.lift a a' e, IsOpenImmersion.of_comp _ (pullback.fst (j i) (j i')), ⟨w, ?_⟩, ?_⟩
    · apply (pullback.fst (j i) (j i')).isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, h1, hw]
    · rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, e']
  exact ⟨𝒰.glueMorphisms g hg, fun i => 𝒰.ι_glueMorphisms g hg i⟩
end GlobalTheory.FamRep
