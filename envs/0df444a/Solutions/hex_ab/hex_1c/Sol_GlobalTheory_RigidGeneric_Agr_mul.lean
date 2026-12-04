-- Prove2me | solution 1 for GlobalTheory.RigidGeneric.Agr.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:42:45.175964+00:00
-- url     : https://prove2.me/submissions/ea10f5fa-511b-4db2-bed3-773e7ddb9694

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PolAVNonzeroLocusCoverAffine
import Definitions.hex_5a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenericFibreIsoOfCompatibleThickenings
import Theorems.hex_41.hex_b5.Thm_GlobalTheory_RigidGeneric_sw_mul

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
theorem _root_.solution {s : H0 L n} {t : H0 L m} {d : H0 L (n + m)} {s' : H0 L' n} {t' : H0 L' m} {d' : H0 L' (n + m)}
    (h : Agr φ φ' C u u' s s') (h' : Agr φ φ' C u u' t t') (e : fn d = fn s * fn t)
    (e' : fn d' = fn s' * fn t') : Agr φ φ' C u u' d d' := fun Z r z i j j' hC hj hj' => by
  rw [sw_mul e (r ≫ φ) z hj, sw_mul e' (r ≫ φ') z hj', pow_add, pow_add, Units.val_mul, Units.val_mul,
    _root_.mul_mul_mul_comm, h Z r z i j j' hC hj hj', h' Z r z i j j' hC hj hj', _root_.mul_mul_mul_comm]
end Agr
end GlobalTheory.RigidGeneric
