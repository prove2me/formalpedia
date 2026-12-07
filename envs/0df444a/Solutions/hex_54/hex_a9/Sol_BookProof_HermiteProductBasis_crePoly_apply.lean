-- Prove2me | solution 1 for BookProof.HermiteProductBasis.crePoly_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:45:40.172811+00:00
-- url     : https://prove2.me/submissions/c1383ebf-16a5-4762-a71e-7b0715e80693

-- Generated from ChapterHermiteProductBasis.lean — theorem BookProof.HermiteProductBasis.crePoly_apply
import Mathlib
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
open BookProof.HermiteProductBasis







open MeasureTheory MvPolynomial BookProof.HermiteCore BookProof.HermiteProductCore

noncomputable section

variable {d : ℕ}
theorem solution (i : Fin d) (p : MvPolynomial (Fin d) ℂ) :
    crePoly i p = X i * p - pderiv i p := by 
  rfl
