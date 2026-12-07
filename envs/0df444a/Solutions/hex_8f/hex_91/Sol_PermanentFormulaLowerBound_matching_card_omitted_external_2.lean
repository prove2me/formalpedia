-- Prove2me | solution 2 for PermanentFormulaLowerBound.matching_card_omitted_external
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:01.425675+00:00
-- url     : https://prove2.me/submissions/7d5e3942-b52b-4ab0-9738-fa88f8e8624f

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentFormulaLowerBound
universe u v w
open scoped BigOperators Kronecker Matrix IntermediateField.algebraAdjoinAdjoin
theorem solution {m : ℕ} (b : Fin m) :
    Fintype.card {j : Fin m // j ≠ b} = m - 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
