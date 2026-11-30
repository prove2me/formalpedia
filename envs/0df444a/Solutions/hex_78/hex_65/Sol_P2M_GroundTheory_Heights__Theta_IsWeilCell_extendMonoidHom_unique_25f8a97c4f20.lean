-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_IsWeilCell_extendMonoidHom_unique_25f8a97c4f20
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:52.175915+00:00
-- url     : https://prove2.me/submissions/2aabd6d2-fd59-4ac7-bc2c-99face9ff391

import Mathlib
import Definitions.hex_34.hex_5c.Def_GroundTheory_HeightsAndTheta_Theta_Weil_Birational
import Theorems.hex_18.hex_5b.Thm_P2M_GroundTheory_Heights__Theta_IsWeilCell_extendMonoidHom_apply_of_mem_de414c3e5597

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
theorem _root_.solution (hΩ : IsWeilCell Ω) (hS : IsMulOn Ω S) {x₀ : G} (hx₀ : x₀ ∈ Ω)
    (hu : IsUnit (S x₀)) (Φ : G →* N) (hΦ : ∀ x ∈ Ω, Φ x = S x) :
    Φ = hΩ.extendMonoidHom hS hx₀ hu :=
  hΩ.monoidHom_ext fun x hx => by rw [hΦ x hx, hΩ.extendMonoidHom_apply_of_mem hS hx₀ hu hx]
end GroundTheory.Heights₂.Theta.IsWeilCell
