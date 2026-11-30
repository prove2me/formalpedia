-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.marked_iff_witness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:35:17.152973+00:00
-- url     : https://prove2.me/submissions/7ad4bcae-e72c-4e5e-9924-f83699c8b114

import Mathlib

set_option autoImplicit false

open Pointwise in
theorem solution (A B R : Finset ℤ) (hR : R ⊆ A) (c : ℤ) :
    c ∈ R + B ↔ (R ∩ A.filter (fun a => c - a ∈ B)).Nonempty := by
  rw [Finset.mem_add]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨a, Finset.mem_inter.mpr ⟨ha, Finset.mem_filter.mpr ⟨hR ha, ?_⟩⟩⟩
    simpa using hb
  · rintro ⟨a, ha⟩
    rw [Finset.mem_inter, Finset.mem_filter] at ha
    exact ⟨a, ha.1, c - a, ha.2.2, by ring⟩
