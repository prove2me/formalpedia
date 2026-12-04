-- Prove2me | solution 1 for GlobalTheory.RigidGeneric.Agr.zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:46:15.682165+00:00
-- url     : https://prove2.me/submissions/de4513be-2555-46a1-a699-2bcaaa558904

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PolAVNonzeroLocusCoverAffine
import Definitions.hex_5a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenericFibreIsoOfCompatibleThickenings
import Theorems.hex_01.hex_ef.Thm_GlobalTheory_RigidGeneric_sw_zero
import Theorems.hex_7e.hex_9d.Thm_GlobalTheory_RigidGeneric_app_eq_zero
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RigidGeneric
open GlobalTheory.SecRingIso ReciprocityTheory.ChartRestriction.G.DVR
variable {W X X' X'' Z : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {k n m : ℕ}
  {R S : Type} [CommRing R] [CommRing S]
variable {Idx : Type} {φ : W ⟶ X} {φ' : W ⟶ X'} {C : W → Idx → Prop}
  {u : ∀ (Z : Scheme.{0}) (_ : Z ⟶ W) (z : Z), Idx → L.ι → (Z.presheaf.stalk z)ˣ}
  {u' : ∀ (Z : Scheme.{0}) (_ : Z ⟶ W) (z : Z), Idx → L'.ι → (Z.presheaf.stalk z)ˣ}
namespace GlobalTheory.RigidGeneric
namespace Agr
theorem _root_.solution (hL' : L'.IsLB) (hC : ∀ y, ∃ i, C y i) {s : H0 L k} {s' : H0 L' k} (h : Agr φ φ' C u u' s s')
    (e : fn s' = 0) (j) : (φ.app (ch L j)).hom (fn s j) = 0 := app_eq_zero φ (fun y j hj => by
  obtain ⟨i, hi⟩ := hC y
  obtain ⟨j', hj'⟩ := exists_chart hL' (φ' y)
  have := h W (𝟙 W) y i j j' hi hj hj'
  rwa [sw_zero e (𝟙 W ≫ φ') y hj', mul_zero, Units.mul_right_eq_zero, Category.id_comp] at this) j
end Agr
end GlobalTheory.RigidGeneric
