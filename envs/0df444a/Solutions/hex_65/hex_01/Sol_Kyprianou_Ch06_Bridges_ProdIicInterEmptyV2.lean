-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdIicInterEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:12:02.047466+00:00
-- url     : https://prove2.me/submissions/0173641f-ae62-485d-a6c0-79a41cdf0edd

import Mathlib
set_option autoImplicit false
theorem solution (E : Type) (s : NNReal) :
    {a : NNReal × E | a.1 ≤ s} ∩ {a : NNReal × E | s < a.1} = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨h1, h2⟩ := h
  have h1p : x.1 ≤ s := h1
  have h2p : s < x.1 := h2
  exact (not_lt_of_ge h1p) h2p
