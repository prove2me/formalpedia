-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.char_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:39:26.709951+00:00
-- url     : https://prove2.me/submissions/69bce5d4-bd4a-436b-be17-a36631813994

import Mathlib
import Definitions.hex_9b.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution {G : Type*} [Group G] (α β : G →* ℂˣ) (N : ℕ) (hN : 0 < N) (hα : ∀ t, α t ^ N = 1) (q : ℕ)
    (h1 : ∀ t, ∃ j : ℕ, β t = α t ^ q ^ j) : ∃ j : ℕ, ∀ t, β t = α t ^ q ^ j := by
  have : NeZero N := ⟨hN.ne'⟩
  have hle : α.range ≤ rootsOfUnity N ℂ := by
    rintro _ ⟨t, rfl⟩
    exact (mem_rootsOfUnity _ _).2 (hα t)
  have : Finite α.range := Finite.of_injective _ (Subgroup.inclusion_injective hle)
  obtain ⟨⟨_, t₀, rfl⟩, h0⟩ := IsCyclic.exists_generator (α := α.range)
  obtain ⟨j, hj⟩ := h1 t₀
  refine ⟨j, fun t => ?_⟩
  obtain ⟨k, hk⟩ := h0 ⟨α t, t, rfl⟩
  have hk' : α t₀ ^ k = α t := congrArg Subtype.val hk
  obtain ⟨i, hi⟩ := h1 (t * (t₀ ^ k)⁻¹)
  rw [map_mul α, map_inv α, map_zpow α, hk', mul_inv_cancel, one_pow, map_mul, map_inv, map_zpow,
    mul_inv_eq_one] at hi
  rw [hi, hj, ← hk', ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
end DiscreteGroups.sglob.DzType
