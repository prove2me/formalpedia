-- Prove2me | solution 1 for PvsNP.sparse_graft_preserves_input
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T20:26:47.405562+00:00
-- url     : https://prove2.me/submissions/cbfec554-5aca-429e-b886-f3d2b93701d4

import Mathlib

set_option autoImplicit false

theorem solution {F I J : Type*}
    [Field F] [Fintype I] [DecidableEq I] [DecidableEq F]
    (observe : (I → F) →ₗ[F] (J → F)) (inputSlots : Finset I) (outputSlots : Finset J)
    (base donor : I → F)
    (noSparse : ∀ change, observe change = 0 → hammingNorm change ≤ inputSlots.card → change = 0)
    (sameLocal : ∀ j ∈ outputSlots, observe donor j = observe base j)
    (graftActive : ∀ j ∈ outputSlots,
      observe (fun i => if i ∈ inputSlots then donor i else base i) j = observe donor j)
    (graftInactive : ∀ j ∉ outputSlots,
      observe (fun i => if i ∈ inputSlots then donor i else base i) j = observe base j) :
    ∀ i ∈ inputSlots, donor i = base i := by
  let hybrid (i : I) := if i ∈ inputSlots then donor i else base i
  have same : observe hybrid = observe base := by
    funext j
    by_cases own : j ∈ outputSlots
    · exact (graftActive j own).trans (sameLocal j own)
    · exact graftInactive j own
  have supported : hammingNorm (hybrid - base) ≤ inputSlots.card := by
    apply Finset.card_le_card
    intro i hit
    have different := (Finset.mem_filter.mp hit).2
    by_contra outside
    exact different (by simp [hybrid, outside])
  have zero := noSparse (hybrid - base) (by rw [map_sub, same, sub_self]) supported
  have identical : hybrid = base := sub_eq_zero.mp zero
  intro i owned
  simpa [hybrid, owned] using congrFun identical i

#print axioms solution
