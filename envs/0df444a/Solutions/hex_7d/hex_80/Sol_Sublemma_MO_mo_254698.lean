-- Prove2me | solution 1 for Sublemma.MO.mo_254698
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:42:14.017693+00:00
-- url     : https://prove2.me/submissions/f2b0d47f-ad83-4a3e-aef5-cb8f72c62096

import Mathlib
import Definitions.hex_4a.hex_17.Def_Sublemma_Rem_mo_254698

set_option autoImplicit false

open Problem

open Problem

theorem solution : (∀ p ∈ V, g1 p ∈ V ∧ g2 p ∈ V) ∧ (∀ p : ℤ × ℤ × ℤ, g1 (g1 p) = p) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, z⟩ h
    simp only [V, Set.mem_setOf_eq, g1, g2] at h ⊢
    constructor
    · linarith
    · linear_combination h
  · rintro ⟨x, y, z⟩
    simp [g1]
