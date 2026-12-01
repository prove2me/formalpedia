-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivingSetInterV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:36:50.743388+00:00
-- url     : https://prove2.me/submissions/e0b6753a-125e-48cd-b84f-7318aaa2203d

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution {Omega : Type} (life : Omega → WithTop NNReal) (s t : NNReal) : {w : Omega | (t : WithTop NNReal) < life w} ∩ {w : Omega | (s : WithTop NNReal) < life w} = {w : Omega | ((max s t : NNReal) : WithTop NNReal) < life w} := by
  ext w
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨ht, hs⟩
    rcases max_choice s t with h | h
    · rw [h]
      exact hs
    · rw [h]
      exact ht
  · intro h
    constructor
    · have hle : t ≤ max s t := le_max_right s t
      have hle' : (t : WithTop NNReal) ≤ ((max s t : NNReal) : WithTop NNReal) := by
        exact_mod_cast hle
      exact lt_of_le_of_lt hle' h
    · have hle : s ≤ max s t := le_max_left s t
      have hle' : (s : WithTop NNReal) ≤ ((max s t : NNReal) : WithTop NNReal) := by
        exact_mod_cast hle
      exact lt_of_le_of_lt hle' h
