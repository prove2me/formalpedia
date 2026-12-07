-- Prove2me | solution 2 for GroundTheory.ProfCoh.coindPairing_tmul_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:41:09.191857+00:00
-- url     : https://prove2.me/submissions/059b97df-1625-4cec-a8b8-91dae52c2a73

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_dd.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConjHomotopyFunCupCochainZeroRight
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory TensorProduct GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] (V : Subgroup G) {N₁ N₂ N₃ : Rep.{u} k V}
  (μ : N₁ ⊗ N₂ ⟶ N₃)
theorem solution (f : Rep.coind V.subtype N₁) (g : Rep.coind V.subtype N₂) (y : G) :
    ((coindPairing V μ).hom (f ⊗ₜ[k] g : (Rep.coind V.subtype N₁ ⊗ Rep.coind V.subtype N₂ :
      Rep k G))).1 y = μ.hom (f.1 y ⊗ₜ[k] g.1 y) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
