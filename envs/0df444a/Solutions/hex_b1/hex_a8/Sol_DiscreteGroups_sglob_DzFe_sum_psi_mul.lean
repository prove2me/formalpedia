-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.sum_psi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:52:05.691993+00:00
-- url     : https://prove2.me/submissions/e5dbf031-2d46-40f1-a7e1-3c04f1e39ffb

import Mathlib
import Definitions.hex_07.hex_b3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeOrth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime]
namespace DiscreteGroups.sglob.DzFe
theorem _root_.solution (ψ₀ : AddChar (ZMod g) Circle) (hψ : ψ₀ ≠ 1) (c : ZMod g) :
    ∑ t : ZMod g, (ψ₀ (t * c) : ℂ) = if c = 0 then (g : ℂ) else 0 := by
  split_ifs with hc
  · subst hc; simp [ZMod.card]
  · obtain ⟨s, hs⟩ : ∃ s, ψ₀ s ≠ 1 := by
      by_contra h
      push Not at h
      exact hψ (by ext s; rw [h s, AddChar.one_apply])
    have key : (ψ₀ s : ℂ) * ∑ t : ZMod g, (ψ₀ (t * c) : ℂ) = ∑ t : ZMod g, (ψ₀ (t * c) : ℂ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (s * c⁻¹)) _ _ (fun t => ?_)
      rw [Equiv.coe_addRight, add_mul, mul_assoc, inv_mul_cancel₀ hc, mul_one, AddChar.map_add_eq_mul,
        Circle.coe_mul, mul_comm]
    have hs' : (ψ₀ s : ℂ) ≠ 1 := fun h => hs (Circle.ext (by simpa using h))
    have : ((ψ₀ s : ℂ) - 1) * ∑ t : ZMod g, (ψ₀ (t * c) : ℂ) = 0 := by rw [sub_mul, key, one_mul, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hs')
end DiscreteGroups.sglob.DzFe
