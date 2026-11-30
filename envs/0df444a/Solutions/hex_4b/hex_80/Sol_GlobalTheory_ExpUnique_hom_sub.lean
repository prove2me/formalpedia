-- Prove2me | solution 1 for GlobalTheory.ExpUnique.hom_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:31:00.322332+00:00
-- url     : https://prove2.me/submissions/b681faeb-251b-4bcc-bb3c-2f63ed1c9cf9

import Mathlib
import Definitions.hex_b4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueRealLinearOfEventuallyAddModDiscrete
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsInvariantNatLengthLattice
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ObjMapUniqueOfIsDominant
import Definitions.hex_1c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExpEqOfPeriodsOfMarking

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set
open GlobalTheory GlobalTheory.ExpUnique
variable {V : Type*} [AddCommGroup V] {Q : Type*} [Group Q] {e : V → Q}
namespace GlobalTheory.ExpUnique
theorem _root_.solution (he : ∀ z w, e (z + w) = e z * e w) (z w : V) : e (z - w) = e z * (e w)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← he, sub_add_cancel]
end GlobalTheory.ExpUnique
