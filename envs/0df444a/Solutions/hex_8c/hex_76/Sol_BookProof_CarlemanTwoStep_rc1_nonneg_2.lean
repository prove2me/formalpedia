-- Prove2me | solution 2 for BookProof.CarlemanTwoStep.rc1_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:59:31.541085+00:00
-- url     : https://prove2.me/submissions/d883097e-190f-486e-8d46-07a18ba680f8

-- Generated from ChapterCarlemanTwoStep.lean — theorem BookProof.CarlemanTwoStep.rc1_nonneg
import Definitions.hex_81.hex_6a.Def_ChapterHermiteCarlemanEsaPromoted
import Mathlib
import Definitions.hex_d9.hex_61.Def_ChapterCarlemanTwoStepPromoted
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
open BookProof.CarlemanTwoStep



open Finset
open BookProof.HermiteCarleman

noncomputable section

variable {d : ℕ}

variable {u : (Fin d →₀ ℕ) → ℂ}
theorem solution (a : Fin d →₀ ℕ) (i : Fin d) : 0 ≤ rc1 a i := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
