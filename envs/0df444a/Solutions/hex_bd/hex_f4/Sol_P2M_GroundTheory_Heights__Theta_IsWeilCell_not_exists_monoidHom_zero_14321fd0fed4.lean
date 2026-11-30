-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_IsWeilCell_not_exists_monoidHom_zero_14321fd0fed4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:57.695596+00:00
-- url     : https://prove2.me/submissions/7a7f7512-360b-4531-a90d-67f64133ae34

import Mathlib
import Definitions.hex_34.hex_5c.Def_GroundTheory_HeightsAndTheta_Theta_Weil_Birational

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open scoped Pointwise
open GroundTheory.Heights₂.Theta.IsWeilCell
variable {G : Type*} [Group G] {Ω : Set G}
variable {M : Type*} [Semigroup M] {R : G → M}
variable {N : Type*} [Monoid N] {S : G → N}
namespace GroundTheory.Heights₂.Theta.IsWeilCell
theorem _root_.solution (G : Type*) [Group G] :
    IsWeilCell (Set.univ : Set G) ∧ IsMulOn (Set.univ : Set G) (fun _ => (0 : ℕ)) ∧
      ¬ ∃ Φ : G →* ℕ, ∀ x ∈ (Set.univ : Set G), Φ x = 0 := by
  refine ⟨⟨fun _ _ => trivial, fun _ => ⟨1, fun _ _ => trivial⟩⟩, fun _ _ _ _ _ => by simp, ?_⟩
  rintro ⟨Φ, hΦ⟩
  have := hΦ 1 trivial
  rw [map_one] at this
  exact one_ne_zero this
end GroundTheory.Heights₂.Theta.IsWeilCell
