-- Prove2me | solution 1 for BookProof.HermiteProductBasis.pderiv_aeval_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:02:00.003577+00:00
-- url     : https://prove2.me/submissions/c6703d2a-b52a-43e9-b7bb-da0bb6ea506a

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
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
