-- Prove2me | solution 2 for GlobalTheory.Cube.res_directSum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:15:27.474479+00:00
-- url     : https://prove2.me/submissions/b4d0a9fd-bf90-456e-926a-7395993cd695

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
