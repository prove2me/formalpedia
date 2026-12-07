-- Prove2me | solution 2 for BookProof.NavierStokesFlow.SignedShift.SignedHop.maj_sym
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:54.753557+00:00
-- url     : https://prove2.me/submissions/8b5455a6-8a4c-4f8a-9799-d7a09fa127f6

-- Generated from ChapterNavierStokesSignedShift.lean — theorem BookProof.NavierStokesFlow.SignedShift.SignedHop.maj_sym
import Mathlib
import Definitions.hex_30.hex_72.Def_ChapterNavierStokesSignedShift
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.SignedShift
open BookProof.NavierStokesFlow.SignedShift.SignedHop









open scoped ENNReal




variable {ι : Type*}



variable {sym : ι → ℝ} (S : SignedHop ι sym)
theorem solution : S.maj.sym = sym := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
