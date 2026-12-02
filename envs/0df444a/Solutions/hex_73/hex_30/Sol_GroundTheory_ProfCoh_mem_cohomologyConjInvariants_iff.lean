-- Prove2me | solution 1 for GroundTheory.ProfCoh.mem_cohomologyConjInvariants_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:17:20.220458+00:00
-- url     : https://prove2.me/submissions/b88fccfe-4a08-4f4b-a757-c86c73948662

import Mathlib
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Theorems.hex_2f.hex_68.Thm_GroundTheory_ProfCoh_cohomologyConjRep_mk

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
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
variable [CompactSpace N]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) (x : cohomology (Rep.res N.subtype A) n) :
    x ∈ cohomologyConjInvariants A N n ↔ x ∈ (cohomologyConjRep A N n).invariants := by
  refine ⟨fun hx q => ?_, fun hx g => ?_⟩
  · induction q using QuotientGroup.induction_on with
    | H g => rw [cohomologyConjRep_mk]; exact hx g
  · rw [← cohomologyConjRep_mk]
    exact hx _
end GroundTheory.ProfCoh
