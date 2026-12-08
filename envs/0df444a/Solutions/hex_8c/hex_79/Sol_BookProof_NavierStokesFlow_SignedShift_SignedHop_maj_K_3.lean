-- Prove2me | solution 3 for BookProof.NavierStokesFlow.SignedShift.SignedHop.maj_K
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:26.703573+00:00
-- url     : https://prove2.me/submissions/d9c48106-d3c1-48b1-8044-b55435985671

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
  | (try unfold S.maj.K; try unfold S.K; first | rfl | ring | abel | norm_num | simp_all | grind)
