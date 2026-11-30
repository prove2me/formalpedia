-- Prove2me | solution 1 for GroundTheory.PAdicHodge.rank_saturation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:45:25.31108+00:00
-- url     : https://prove2.me/submissions/4b0cd5b0-1452-4aa0-a64b-97acf4d8ca13

import Mathlib
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open Module Submodule
variable {R : Type*} [CommRing R] [IsDomain R]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {N N₁ N₂ : Submodule R M}
variable (N)
namespace GroundTheory.PAdicHodge
theorem _root_.solution : Module.rank R (saturation N) = Module.rank R N := by
  let N₀ : Submodule R (saturation N) := N.comap (saturation N).subtype
  have h0 : Module.rank R (saturation N ⧸ N₀) = 0 := by
    rw [rank_eq_zero_iff]
    intro q
    obtain ⟨x, rfl⟩ := N₀.mkQ_surjective q
    obtain ⟨r, hr, hx⟩ := x.2
    refine ⟨r, hr, ?_⟩
    rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hx
  have h := HasRankNullity.rank_quotient_add_rank N₀
  rw [h0, zero_add] at h
  rw [← h]
  exact (Submodule.comapSubtypeEquivOfLe (le_saturation N)).rank_eq
end GroundTheory.PAdicHodge
