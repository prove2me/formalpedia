-- Prove2me | solution 1 for BookProof.HermiteLadder.hamPolyL_apply
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-04T14:56:04.708144+00:00
-- url     : https://prove2.me/submissions/ea2d07a9-a9c6-441a-8007-3edeb5180f91

-- Generated from ChapterHermiteLadderOrder.lean — solution of BookProof.HermiteLadder.hamPolyL_apply
import Mathlib
import Definitions.hex_c5.hex_97.Def_ChapterHermiteLadderOrder
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_7a.hex_62.Def_ChapterDegSchrodingerCore
open BookProof.HermiteLadder




open MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs BookProof.DegSchrodinger
open scoped ENNReal

noncomputable section

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (S : Finset (Fin d)) (q p : MvPolynomial (Fin d) ℂ) :
    hamPolyL S q p = kinPolyS S p + q * p := rfl
