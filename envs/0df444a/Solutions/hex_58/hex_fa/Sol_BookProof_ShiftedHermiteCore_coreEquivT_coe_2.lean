-- Prove2me | solution 2 for BookProof.ShiftedHermiteCore.coreEquivT_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:15.696516+00:00
-- url     : https://prove2.me/submissions/1fb5da0f-7567-4efc-b888-66be7d0a4bb3

import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
-- Generated from ChapterShiftedHermiteCore.lean — theorem BookProof.ShiftedHermiteCore.coreEquivT_coe
import Mathlib
import Definitions.hex_c6.hex_c6.Def_ChapterShiftedHermiteCore
import Definitions.hex_4a.hex_7b.Def_ChapterNavierStokesDiffFarisLavine
import Definitions.hex_c6.hex_c6.Def_ChapterShiftedHermiteCore
open BookProof.ShiftedHermiteCore










open MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HyperbolicQuadratic

noncomputable section

variable {d : ℕ}
theorem solution (a k : Vd d) (p : MvPolynomial (Fin d) ℂ) :
    ((coreEquivT a k p : polyGaussCoreT a k) : L2d d) = pgLpT a k p := by 
  rfl
