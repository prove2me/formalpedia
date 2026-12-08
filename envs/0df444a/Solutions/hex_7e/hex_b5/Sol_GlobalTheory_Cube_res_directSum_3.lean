-- Prove2me | solution 3 for GlobalTheory.Cube.res_directSum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:57:26.744547+00:00
-- url     : https://prove2.me/submissions/df9bf093-b146-40ee-b327-cff4325f8836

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
theorem solution (A : κ → Cube.{v} ι R) {s t : Finset ι} (h : s ⊆ t) :
    Cube.res (Cube.directSum A) h = DirectSum.lmap fun k => Cube.res (A k) h := by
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
  | (try unfold Cube.res; try unfold Cube.directSum; try unfold DirectSum.lmap; first | rfl | ring | abel | norm_num | simp_all | grind)
