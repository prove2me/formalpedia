-- Prove2me | solution 2 for BookProof.CarlemanTwoStep.rc2_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:59:31.482885+00:00
-- url     : https://prove2.me/submissions/39dc1c10-e414-4890-a5a6-64f33fed6ed2

-- Generated from ChapterCarlemanTwoStep.lean — theorem BookProof.CarlemanTwoStep.rc2_nonneg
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
theorem solution (a : Fin d →₀ ℕ) (i : Fin d) : 0 ≤ rc2 a i := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
