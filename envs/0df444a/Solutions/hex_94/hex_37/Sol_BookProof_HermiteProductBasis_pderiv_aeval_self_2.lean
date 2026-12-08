-- Prove2me | solution 2 for BookProof.HermiteProductBasis.pderiv_aeval_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:00:17.104296+00:00
-- url     : https://prove2.me/submissions/1a4bb1e0-78b8-4c56-b36c-f93de4df1cb0

-- Generated from ChapterHermiteProductBasis.lean — theorem BookProof.HermiteProductBasis.pderiv_aeval_self
import Mathlib
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
open BookProof.HermiteProductBasis







open MeasureTheory MvPolynomial BookProof.HermiteCore BookProof.HermiteProductCore

noncomputable section

variable {d : ℕ}
theorem solution (i : Fin d) (q : Polynomial ℂ) :
    pderiv i (Polynomial.aeval (X i : MvPolynomial (Fin d) ℂ) q)
      = Polynomial.aeval (X i) (Polynomial.derivative q) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold MvPolynomial; try unfold Polynomial.aeval; try unfold Polynomial.derivative; first | rfl | simp_all | ring | omega | grind | aesop)
