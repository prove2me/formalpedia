-- Prove2me | solution 1 for Sublemma.MO.mo_164983
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:30:50.579395+00:00
-- url     : https://prove2.me/submissions/dd525481-e9bc-48bc-aca6-b8b45fd09022

import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.Tactic.NormNum

set_option autoImplicit false

theorem solution : ∀ {G : Type*} [Group G] [Finite G] (_h : Nat.card G = 4),
    (IsCyclic G ∨ IsKleinFour G) ∧ ¬(IsCyclic G ∧ IsKleinFour G) := by
  intro G _ _ h
  have h4 : Nat.card G = 2 ^ 2 := by norm_num [h]
  by_cases hc : IsCyclic G
  · constructor
    · left; exact hc
    · intro hn
      have hk : Monoid.exponent G = 2 := hn.2.exponent_two
      have he := hc.exponent_eq_card
      omega
  · have hex : Monoid.exponent G = 2 :=
      (not_isCyclic_iff_exponent_eq_prime (by decide : Nat.Prime 2) h4).mp hc
    constructor
    · right; exact ⟨h, hex⟩
    · intro hn
      exact hc hn.1
