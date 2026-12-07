-- Prove2me | solution 2 for GlobalTheory.Cube.directSum_obj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:01:15.708586+00:00
-- url     : https://prove2.me/submissions/93ed0635-311f-4c77-953d-0c8f3cfa15f5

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
