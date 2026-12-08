-- Prove2me | solution 4 for GlobalTheory.isSaturatedSubmodule_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:46:08.282676+00:00
-- url     : https://prove2.me/submissions/d5d1467b-9cca-4b0e-9a8e-b23ff8c278fd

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
