-- Prove2me | solution 2 for BookProof.GaussCoreQuadBounds.shiftNorm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:00:04.536249+00:00
-- url     : https://prove2.me/submissions/3c4ddece-34a5-43ad-bad5-bbda3fc8b5b9

-- Generated from ChapterGaussCoreQuadBounds.lean — theorem BookProof.GaussCoreQuadBounds.shiftNorm_nonneg
import Mathlib
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
open BookProof.GaussCoreQuadBounds








open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.FarisLavine

noncomputable section

variable {D : ℕ}
theorem solution (p : MvPolynomial (Fin D) ℂ) : 0 ≤ shiftNorm p := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
