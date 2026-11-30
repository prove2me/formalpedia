-- Prove2me | solution 1 for GlobalTheory.HkSetDesc.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:07:16.087905+00:00
-- url     : https://prove2.me/submissions/d9232867-cd58-4ad5-943b-404c6e53b9b2

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_47.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeOfIsPullback
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_8a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeSetDescends
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
open GlobalTheory GlobalTheory.HkSetDesc
namespace GlobalTheory.HkSetDesc
theorem _root_.solution {S S' : Scheme.{0}} (f : S' ⟶ S) [Surjective f] {k : Type} [Field k] (x : Sp k ⟶ S) :
    ∃ (k' : Type) (_ : Field k') (_ : IsAlgClosed k') (β : k →+* k') (x' : Sp k' ⟶ S'), x' ≫ f = spMap β ≫ x := by
  obtain ⟨s', hs'⟩ := Surjective.surj (f := f) (x.base (IsLocalRing.closedPoint k))
  obtain ⟨q, hq, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := x) s' (IsLocalRing.closedPoint k) hs'
  obtain ⟨g, hg⟩ : ∃ g : Spec ((pullback f x).residueField q) ⟶ Sp k,
      g = (pullback f x).fromSpecResidueField q ≫ pullback.snd f x := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Spec ((pullback f x).residueField q) ⟶ S',
      h = (pullback f x).fromSpecResidueField q ≫ pullback.fst f x := ⟨_, rfl⟩
  have hgh : h ≫ f = g ≫ x := by
    rw [hg, hh, Category.assoc, Category.assoc, pullback.condition]
  let j := algebraMap ((pullback f x).residueField q) (AlgebraicClosure ((pullback f x).residueField q))
  refine ⟨AlgebraicClosure ((pullback f x).residueField q), inferInstance, inferInstance,
    j.comp (Spec.preimage g).hom, Spec.map (CommRingCat.ofHom j) ≫ h, ?_⟩
  have hβ : spMap (j.comp (Spec.preimage g).hom) =
      Spec.map (CommRingCat.ofHom j) ≫ Spec.map (Spec.preimage g) := by
    rw [← Spec.map_comp]
    rfl
  rw [hβ, Spec.map_preimage, Category.assoc, Category.assoc, hgh]
end GlobalTheory.HkSetDesc
