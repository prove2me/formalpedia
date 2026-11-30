-- Prove2me | solution 1 for GroundTheory.Automorphic.fixedVectors_eq_invariants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T04:46:30.61489+00:00
-- url     : https://prove2.me/submissions/0db36d8d-9632-4617-9460-c5212b54a250

import Mathlib
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_f8.hex_61.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StabilizerOf
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Theorems.hex_28.hex_6b.Thm_GroundTheory_Automorphic_mem_fixedVectors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Set Filter Topology
variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V)
namespace GroundTheory.Automorphic
theorem _root_.solution (H : Subgroup G) :
    fixedVectors ρ H = Representation.invariants (ρ.comp H.subtype) := by
  ext v
  simp [mem_fixedVectors, Representation.mem_invariants]
end GroundTheory.Automorphic
