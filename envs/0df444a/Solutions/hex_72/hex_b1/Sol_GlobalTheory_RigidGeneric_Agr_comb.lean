-- Prove2me | solution 1 for GlobalTheory.RigidGeneric.Agr.comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:46:42.449328+00:00
-- url     : https://prove2.me/submissions/de660858-e41c-485c-9903-bddb132ab88f

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PolAVNonzeroLocusCoverAffine
import Definitions.hex_5a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenericFibreIsoOfCompatibleThickenings
import Theorems.hex_95.hex_f3.Thm_GlobalTheory_RigidGeneric_sw_comb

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
theorem _root_.solution {p : X ⟶ Sp R} {p' : X' ⟶ Sp R} (hp : φ ≫ p = φ' ≫ p') {s t d : H0 L k} {s' t' d' : H0 L' k} {c : R}
    (h : Agr φ φ' C u u' s s') (h' : Agr φ φ' C u u' t t') (e : fn d = fn s + consts L p c * fn t)
    (e' : fn d' = fn s' + consts L' p' c * fn t') : Agr φ φ' C u u' d d' := fun Z r z i j j' hC hj hj' => by
  rw [sw_comb e (r ≫ φ) z hj, sw_comb e' (r ≫ φ') z hj', Category.assoc, Category.assoc, hp]
  linear_combination h Z r z i j j' hC hj hj' + cst (r ≫ φ' ≫ p') z c * h' Z r z i j j' hC hj hj'
end Agr
end GlobalTheory.RigidGeneric
