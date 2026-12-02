-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdPriorTailShiftImagesDisjointV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:38:34.823386+00:00
-- url     : https://prove2.me/submissions/d9d7137c-09a3-49e1-b2d0-836bbcf042f6

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) :
    Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | a.1 ≤ s} ∩
      Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | s < a.1} = ∅ := by
  ext b
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨hprior, htail⟩ := hx
  obtain ⟨a, ha, rfl⟩ := hprior
  obtain ⟨c, hc, hceq⟩ := htail
  simp only [Set.mem_ofPred_eq] at ha hc
  have hzero : a.1 - s = (0 : NNReal) := tsub_eq_zero_of_le ha
  have hpos : (0 : NNReal) < c.1 - s := tsub_pos_of_lt hc
  have hfst : c.1 - s = a.1 - s := by
    have h := Prod.mk.inj hceq
    exact h.1
  rw [hzero] at hfst
  rw [hfst] at hpos
  exact lt_irrefl _ hpos
