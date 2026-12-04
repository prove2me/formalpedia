-- Prove2me | solution 1 for GroundTheory.ProfCoh.conjCochainFun_comp_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:05:49.506595+00:00
-- url     : https://prove2.me/submissions/9d45ae52-07a7-4571-9266-a44aec45ead8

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
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (V : Subgroup G) {N₁ N₂ N₃ : Rep.{u} k V} (μ : N₁ ⊗ N₂ ⟶ N₃)
namespace GroundTheory.ProfCoh
theorem _root_.solution (ι : H →* G) (x : G) {n : ℕ}
    (Z : (Fin n → G) → Rep.coind V.subtype N₂) (τ : Fin n → mackeySubgroup V ι x) :
    (conjCochainFun (Rep.coind V.subtype N₂) x⁻¹ Z (⇑ι ∘ ⇑(mackeySubgroup V ι x).subtype ∘ τ)).1 x =
      (Z (⇑V.subtype ∘ ⇑(mackeyConj V ι x) ∘ τ)).1 1 := by
  change (Z fun l => x⁻¹⁻¹ * ι (τ l) * x⁻¹).1 (x * x⁻¹) = _
  rw [mul_inv_cancel, inv_inv]
  rfl
end GroundTheory.ProfCoh
