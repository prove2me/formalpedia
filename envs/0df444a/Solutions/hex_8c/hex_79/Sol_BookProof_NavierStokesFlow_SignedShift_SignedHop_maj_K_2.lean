-- Prove2me | solution 2 for BookProof.NavierStokesFlow.SignedShift.SignedHop.maj_K
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:50.532486+00:00
-- url     : https://prove2.me/submissions/67d15971-1dc9-45ee-87f9-e7fd4a4b229a

-- Generated from ChapterNavierStokesSignedShift.lean — theorem BookProof.NavierStokesFlow.SignedShift.SignedHop.maj_K
import Mathlib
import Definitions.hex_30.hex_72.Def_ChapterNavierStokesSignedShift
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.SignedShift
open BookProof.NavierStokesFlow.SignedShift.SignedHop









open scoped ENNReal




variable {ι : Type*}



variable {sym : ι → ℝ} (S : SignedHop ι sym)
theorem solution : S.maj.K = S.K := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
