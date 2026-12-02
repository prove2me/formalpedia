-- Prove2me | solution 1 for GroundTheory.ProfCoh.finrank_invariants_eq_of_linearEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:49:09.387+00:00
-- url     : https://prove2.me/submissions/6a767005-c749-4a6c-ad0e-8c99fa6173cf

import Mathlib
import Definitions.hex_41.hex_fa.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnitsPerm
import Definitions.hex_ee.hex_f8.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CoprimeTwist
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ae.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_OrbitInvariants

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
open Representation MulAction
open scoped TensorProduct
universe u
noncomputable section
variable {k G H V W : Type*} [CommRing k] [Group G] [Group H] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (ρ : Representation k G V)
namespace GroundTheory.ProfCoh
theorem _root_.solution {σ : Representation k G W} (e : V ≃ₗ[k] W)
    (he : ∀ g v, e (ρ g v) = σ g (e v)) :
    Module.finrank k ρ.invariants = Module.finrank k σ.invariants := by
  have hmap : ρ.invariants.map (e : V →ₗ[k] W) = σ.invariants := by
    ext w
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩ g
      change σ g (e v) = e v
      rw [← he, hv g]
    · intro hw
      refine ⟨e.symm w, fun g => e.injective ?_, e.apply_symm_apply w⟩
      rw [he, e.apply_symm_apply, hw g]
  rw [← hmap, LinearEquiv.finrank_map_eq]
end GroundTheory.ProfCoh
