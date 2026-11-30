-- Prove2me | solution 1 for GlobalTheory.HomDescent.spMap_ptBC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:50:02.350409+00:00
-- url     : https://prove2.me/submissions/1e92542c-da31-4a4e-8379-66070b7b40fd

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_0f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SpecialisationNumberFieldAndCountableValues
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HomDescent
open GlobalTheory.Spread
variable {k : Type} [CommRing k] {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable {B : Type} [CommRing B] [Algebra k B] {X : Scheme.{0}} (p : X ⟶ Sp k)
namespace GlobalTheory.HomDescent
theorem _root_.solution {t : Sp B ⟶ X} (ht : t ≫ p = spMap (algebraMap k B)) {C : Type} [CommRing C]
    (m : R ⊗[k] B →+* C) (x : Sp C ⟶ pullback p (spMap (algebraMap k R)))
    (h₁ : x ≫ pullback.fst _ _ =
      spMap (m.comp (Algebra.TensorProduct.includeRight : B →ₐ[k] R ⊗[k] B).toRingHom) ≫ t)
    (h₂ : x ≫ pullback.snd _ _ =
      spMap (m.comp (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] B).toRingHom)) :
    spMap m ≫ ptBC p t ht R = x := by
  apply pullback.hom_ext
  · rw [h₁, ptBC, Category.assoc, pullback.lift_fst, ← Category.assoc, spMap_comp]
  · rw [h₂, ptBC, Category.assoc, pullback.lift_snd, spMap_comp]
end GlobalTheory.HomDescent
