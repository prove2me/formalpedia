-- Prove2me | solution 2 for BookProof.Complexification.Cx.inner_im
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:38:04.343552+00:00
-- url     : https://prove2.me/submissions/f95990b8-b7d1-4606-91d1-a23e22c0bdb4

-- Generated from Complexification.lean — theorem BookProof.Complexification.Cx.inner_im
import Mathlib
import Definitions.hex_99.hex_bf.Def_Complexification
open BookProof.Complexification
open BookProof.Complexification


open scoped RealInnerProductSpace
open RCLike


set_option linter.unusedSectionVars false

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
theorem solution (x y : Cx W) :
    RCLike.im (inner ℂ x y) = inner ℝ x.re y.im - inner ℝ x.im y.re := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
