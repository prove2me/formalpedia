-- Prove2me | solution 2 for BookProof.ChapterLaplacianProduct.diffAt_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:45:33.748634+00:00
-- url     : https://prove2.me/submissions/9701681d-b221-423a-9bc5-7330fe4092f6

-- Generated from ChapterLaplacianProduct.lean — theorem BookProof.ChapterLaplacianProduct.diffAt_fderiv
import Definitions.hex_ac.hex_20.Def_ChapterRadialLaplacian
import Mathlib
import Definitions.hex_25.hex_b8.Def_ChapterLaplacianProduct
open BookProof.ChapterLaplacianProduct



open Filter Laplacian InnerProductSpace BookProof.ChapterRadialLaplacian
open scoped InnerProductSpace RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem solution {f : E → ℝ} {x : E} (h : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fderiv ℝ f) x := by 
  first | fun_prop | exact differentiable_const _ | exact differentiable_id | exact contDiff_const | exact contDiff_id
