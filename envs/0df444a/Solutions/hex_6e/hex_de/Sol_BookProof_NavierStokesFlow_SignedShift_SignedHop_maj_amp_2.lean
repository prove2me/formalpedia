-- Prove2me | solution 2 for BookProof.NavierStokesFlow.SignedShift.SignedHop.maj_amp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:58.980356+00:00
-- url     : https://prove2.me/submissions/a5f07331-5d3f-4055-abba-b4f73cde1d91

-- Generated from ChapterNavierStokesSignedShift.lean — theorem BookProof.NavierStokesFlow.SignedShift.SignedHop.maj_amp
import Mathlib
import Definitions.hex_30.hex_72.Def_ChapterNavierStokesSignedShift
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.SignedShift
open BookProof.NavierStokesFlow.SignedShift.SignedHop









open scoped ENNReal




variable {ι : Type*}



variable {sym : ι → ℝ} (S : SignedHop ι sym)
theorem solution : S.maj.amp = S.bnd := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
