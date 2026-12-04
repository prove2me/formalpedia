-- Prove2me | solution 1 for GroundTheory.ProfCoh.isZero_groupCohomology_one_ideleClassRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:41:48.238226+00:00
-- url     : https://prove2.me/submissions/ec39553d-6d1a-410b-b577-21513c0525c4

import Mathlib
import Definitions.hex_59.hex_72.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelTower
import Definitions.hex_68.hex_0f.Def_GroundTheory_TateCohomology_TateResEqZeroOfNsmulEqZero
import Definitions.hex_57.hex_4e.Def_GroundTheory_TateCohomology_ResCoresPos
import Definitions.hex_41.hex_97.Def_GroundTheory_TateCohomology_Annihilation
import Definitions.hex_37.hex_03.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_NatCardGroupCohomologyTwoIdeleClassRepDvd
import Theorems.hex_2e.hex_f3.Thm_GroundTheory_ProfCoh_eq_zero_of_forall_sylow_map_eq_zero
import Theorems.hex_29.hex_b0.Thm_GroundTheory_ProfCoh_isPGroup_gal_fixedField_sylow
import Theorems.hex_6d.hex_f7.Thm_GroundTheory_GroupCoh_TateAcyclic_of_iso
import Theorems.hex_34.hex_42.Thm_GroundTheory_ProfCoh_isZero_groupCohomology_one_ideleClassRep_of_isPGroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory CategoryTheory.Limits GroundTheory.Global NumberField Module IntermediateField
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [IsGalois K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution :
    IsZero (groupCohomology (ideleClassRep K L) 1) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  have hz : ∀ x : groupCohomology (ideleClassRep K L) 1, x = 0 := fun x =>
    eq_zero_of_forall_sylow_map_eq_zero _ 1 x fun p hp => by
      have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      let P : Sylow p Gal(L/K) := Classical.arbitrary _
      refine ⟨P, ?_⟩
      have h0 := (isZero_groupCohomology_one_ideleClassRep_of_isPGroup
        (isPGroup_gal_fixedField_sylow P)).of_iso
        (groupCohomologyResIdeleClassIso (P : Subgroup Gal(L/K)) 1)
      rw [ModuleCat.isZero_iff_subsingleton] at h0
      exact Subsingleton.elim _ _
  exact ⟨fun x y => by rw [hz x, hz y]⟩
end GroundTheory.ProfCoh
