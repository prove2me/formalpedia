-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivingTopEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:10:16.018098+00:00
-- url     : https://prove2.me/submissions/337181a0-9bf1-4da8-b1d8-c91cc782f709

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution {Omega : Type} (life : Omega → WithTop NNReal) : {w : Omega | (⊤ : WithTop NNReal) < life w} = ∅ := by
  simp
