-- Prove2me | solution 1 for N4Code.swapRows02Code_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:53.933036+00:00
-- url     : https://prove2.me/submissions/403821ce-9bc0-4f3f-98b7-9dd006072402

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) : Equivalent C (swapRows02Code C) := by
  refine ⟨swap02, Equiv.refl (Fin n), swapFlip02 C, ?_⟩
  intro t
  rfl
end N4Code
