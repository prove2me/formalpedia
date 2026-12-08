-- Prove2me | solution 3 for BookProof.NavierStokesFlow.SignedShift.SignedHop.maj_amp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:27.567013+00:00
-- url     : https://prove2.me/submissions/68f67623-a134-4d4e-8662-c1b5145fae3d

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
  | (try unfold S.maj.amp; try unfold S.bnd; first | rfl | ring | abel | norm_num | simp_all | grind)
