-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_IsWeilCell_extend_unique_bc7655c9a12c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:54.92379+00:00
-- url     : https://prove2.me/submissions/bf6f089e-dcd5-4419-b954-7a709113ce8c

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
namespace GroundTheory.Heights₂.Theta.IsWeilCell
theorem _root_.solution (hΩ : IsWeilCell Ω) (hR : IsMulOn Ω R) (Φ : G →ₙ* M)
    (hΦ : ∀ x ∈ Ω, Φ x = R x) : Φ = hΩ.extend hR := by
  ext g
  obtain ⟨x, hx, y, hy, rfl⟩ : g ∈ Ω * Ω := by rw [hΩ.mul_self_eq_univ]; trivial
  rw [map_mul, map_mul, hΦ x hx, hΦ y hy, hΩ.extend_apply_of_mem hR hx,
    hΩ.extend_apply_of_mem hR hy]
end GroundTheory.Heights₂.Theta.IsWeilCell
