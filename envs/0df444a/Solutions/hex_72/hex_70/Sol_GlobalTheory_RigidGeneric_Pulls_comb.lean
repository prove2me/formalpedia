-- Prove2me | solution 1 for GlobalTheory.RigidGeneric.Pulls.comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:46:46.099759+00:00
-- url     : https://prove2.me/submissions/7ba8f5d0-03e5-4037-9370-bb6a5b423ae9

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
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp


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
namespace GlobalTheory.RigidGeneric
namespace Pulls
theorem _root_.solution {w : LB.Iso L' (L.pull F)} {p : X ⟶ Sp R} {p' : X' ⟶ Sp S} {φ : R →+* S}
    (hp : F ≫ p = p' ≫ spMap φ) {s t u : H0 L k} {a b d : H0 L' k} {c : R} (h : Pulls w s a) (h' : Pulls w t b)
    (e : fn u = fn s + consts L p c * fn t) (e' : fn d = fn a + consts L' p' (φ c) * fn b) : Pulls w u d :=
  fun Z r z j i hj hi => by
    rw [sw_comb e (r ≫ F) z hj, sw_comb e' r z hi, h Z r z j i hj hi, h' Z r z j i hj hi, Category.assoc, hp,
      ← Category.assoc, cst_comp]
    ring
end Pulls
end GlobalTheory.RigidGeneric
