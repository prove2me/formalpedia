-- Prove2me | solution 3 for GlobalTheory.Cube.directSum_obj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:58:47.395199+00:00
-- url     : https://prove2.me/submissions/a863cf58-e8a5-4ff4-8e32-4b964fe00744

import Mathlib
import Definitions.hex_59.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsIsoTermComparisonRestrictScalars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
universe v v' u u'
open GlobalTheory
open DirectSum
variable {R : Type u} [Ring R] {κ : Type} [DecidableEq κ]
variable {ι : Type}
omit [DecidableEq κ]
theorem solution (A : κ → Cube.{v} ι R) (s : Finset ι) :
    (Cube.directSum A).obj s = ModuleCat.of R (⨁ k, (A k).obj s) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Cube.directSum; try unfold obj; try unfold ModuleCat.of; first | rfl | ring | abel | norm_num | simp_all | grind)
