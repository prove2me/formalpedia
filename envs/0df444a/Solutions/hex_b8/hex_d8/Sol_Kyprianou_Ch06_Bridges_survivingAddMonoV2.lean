-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivingAddMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:02:12.897767+00:00
-- url     : https://prove2.me/submissions/c232ba21-059a-4777-92e9-bd3932275f5c

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution {Omega : Type} (life : Omega → WithTop NNReal) (s t : NNReal) : {w : Omega | ((s + t : NNReal) : WithTop NNReal) < life w} ⊆ {w : Omega | (s : WithTop NNReal) < life w} := by
  intro w hw
  simp only [Set.mem_ofPred_eq] at hw ⊢
  have hle : s ≤ s + t := le_add_right (le_refl s)
  have hcoe : (s : WithTop NNReal) ≤ ((s + t : NNReal) : WithTop NNReal) := by
    exact WithTop.coe_le_coe.mpr hle
  exact lt_of_le_of_lt hcoe hw
