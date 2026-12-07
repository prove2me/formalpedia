-- Prove2me | solution 2 for BookProof.HermiteRelative.mulXPoly_eq_mulOp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:51:05.130919+00:00
-- url     : https://prove2.me/submissions/6732172b-d83a-47ea-88d9-c582b48582ab

-- Generated from ChapterHermiteRelativeBound.lean — theorem BookProof.HermiteRelative.mulXPoly_eq_mulOp
import Mathlib
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
open BookProof.HermiteRelative









open MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.FarisLavine
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HyperbolicQuadratic

noncomputable section



variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*}





variable {d : ℕ}
theorem solution (i : Fin d) :
    mulXPoly i = BookProof.YangMillsHermite.mulOp (X i : MvPolynomial (Fin d) ℂ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
