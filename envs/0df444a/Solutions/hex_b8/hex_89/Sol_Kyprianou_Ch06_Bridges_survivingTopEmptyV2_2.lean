-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.survivingTopEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:10:12.189248+00:00
-- url     : https://prove2.me/submissions/4c96a060-a278-4795-9a4d-9571fbf4cccc

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution {Omega : Type} (life : Omega → WithTop NNReal) : {w : Omega | (⊤ : WithTop NNReal) < life w} = ∅ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
