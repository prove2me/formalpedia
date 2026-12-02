-- Prove2me | solution 1 for GroundTheory.ProfCoh.natCard_fixedBy_sigma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:02:27.971643+00:00
-- url     : https://prove2.me/submissions/70ee8244-bf18-4600-949b-e12533445017

import Mathlib
import Definitions.hex_5d.hex_22.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Additive
import Definitions.hex_9d.hex_09.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ArtinDefs
import Definitions.hex_f7.hex_5d.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ArtinCount
import Definitions.hex_1e.hex_f7.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_PermLattice
import Definitions.hex_ae.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_OrbitInvariants
import Definitions.hex_15.hex_1b.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ToFunEqZeroOfForallIsCyclic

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
open MulAction Representation
open scoped TensorProduct
universe u
attribute [local instance] QuotientGroup.subsingleton_quotient_top
namespace GroundTheory.ProfCoh
theorem _root_.solution {G : Type*} [Group G] {J : Type*} [Fintype J] (Y : J → Type*)
    [∀ j, MulAction G (Y j)] [∀ j, Finite (Y j)] (x : G) :
    Nat.card (fixedBy (Σ j, Y j) x) = ∑ j, Nat.card (fixedBy (Y j) x) := by
  rw [← Nat.card_sigma]
  refine Nat.card_congr
    { toFun := fun p => ⟨p.1.1, p.1.2, ?_⟩
      invFun := fun p => ⟨⟨p.1, p.2.1⟩, ?_⟩
      left_inv := fun p => rfl
      right_inv := fun p => rfl }
  · obtain ⟨⟨j, y⟩, hp⟩ := p
    exact sigma_mk_injective hp
  · rw [mem_fixedBy, Sigma.smul_mk, (mem_fixedBy.1 p.2.2)]
end GroundTheory.ProfCoh
