-- Prove2me | solution 1 for GlobalTheory.ExpUnique.isClosed_of_closed_near_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:35:10.343972+00:00
-- url     : https://prove2.me/submissions/1a6e3995-9577-4a7c-9739-879c5b4fca61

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
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open Filter Topology Set
open GlobalTheory GlobalTheory.ExpUnique
namespace GlobalTheory.ExpUnique
theorem _root_.solution {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (Γ : AddSubgroup G) (h : ∀ᶠ p in 𝓝 (0 : G), p ∈ closure (Γ : Set G) → p ∈ Γ) : IsClosed (Γ : Set G) := by
  refine isClosed_of_closure_subset fun p hp => ?_
  have ht : Tendsto (fun q => p - q) (𝓝 p) (𝓝 0) := by
    simpa using (continuous_sub_left p).tendsto p
  obtain ⟨q, hq, hqΓ⟩ := mem_closure_iff_nhds.1 hp _ (ht.eventually h)
  have h1 : p - q ∈ Γ.topologicalClosure := Γ.topologicalClosure.sub_mem hp (Γ.le_topologicalClosure hqΓ)
  simpa using Γ.add_mem (hq h1) hqΓ
end GlobalTheory.ExpUnique
