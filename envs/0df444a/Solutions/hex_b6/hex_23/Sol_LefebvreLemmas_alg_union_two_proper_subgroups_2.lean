-- Prove2me | solution 2 for LefebvreLemmas.alg_union_two_proper_subgroups
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:44:36.64449+00:00
-- url     : https://prove2.me/submissions/68c1469d-5129-4022-b2ce-75b146c2af0b

import Mathlib

set_option autoImplicit false

theorem solution {G : Type*} [Group G] (H K : Subgroup G) (hH : H ≠ ⊤) (hK : K ≠ ⊤) :
    ∃ g : G, g ∉ H ∧ g ∉ K := by
  obtain ⟨a, -, ha⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hH)
  obtain ⟨b, -, hb⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hK)
  by_cases haK : a ∈ K
  · by_cases hbH : b ∈ H
    · refine ⟨a * b, fun h => ha ?_, fun h => hb ?_⟩
      · have h' := H.mul_mem h (H.inv_mem hbH)
        simpa using h'
      · have h' := K.mul_mem (K.inv_mem haK) h
        simpa using h'
    · exact ⟨b, hbH, hb⟩
  · exact ⟨a, ha, haK⟩
