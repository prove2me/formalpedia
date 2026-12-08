-- Prove2me | solution 3 for BookProof.HermiteRelative.mulXPoly_eq_mulOp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:47.418691+00:00
-- url     : https://prove2.me/submissions/605c6495-166e-4858-a3a0-3b95f58c4c2a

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold MvPolynomial; first | rfl | omega | ring | norm_num | simp_all | grind)
