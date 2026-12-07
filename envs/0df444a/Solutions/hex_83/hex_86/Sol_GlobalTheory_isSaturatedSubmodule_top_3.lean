-- Prove2me | solution 3 for GlobalTheory.isSaturatedSubmodule_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:56:23.354557+00:00
-- url     : https://prove2.me/submissions/e3255702-0ed7-4b24-89ae-9bec80458ae2

import Mathlib
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped nonZeroDivisors Pointwise
open GlobalTheory
variable {R : Type*} [CommRing R] {M M' : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']
theorem solution : IsSaturatedSubmodule (⊤ : Submodule R M) := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
