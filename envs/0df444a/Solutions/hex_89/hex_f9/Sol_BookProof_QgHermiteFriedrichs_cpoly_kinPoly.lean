-- Prove2me | solution 1 for BookProof.QgHermiteFriedrichs.cpoly_kinPoly
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-13T12:54:54.773877+00:00
-- url     : https://prove2.me/submissions/51003c21-f6a2-4d5a-ac98-12e28010ce80

-- Generated from ChapterQgHermiteFriedrichs.lean — solution of BookProof.QgHermiteFriedrichs.cpoly_kinPoly
import Mathlib
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Theorems.hex_6b.hex_cd.Thm_BookProof_QgHermiteFriedrichs_cpoly_neg
import Theorems.hex_f3.hex_9c.Thm_BookProof_QgHermiteFriedrichs_cpoly_sum
import Theorems.hex_33.hex_b6.Thm_BookProof_QgHermiteFriedrichs_cpoly_coreD
import Definitions.hex_09.hex_60.Def_ChapterBandEnclosure
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
open BookProof.QgHermiteFriedrichs








open MeasureTheory Complex MvPolynomial
open BookProof.HermiteProductCore BookProof.QgHermiteCore BookProof.Starobinsky
open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.FriedrichsExtension

noncomputable section

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (p : MvPolynomial (Fin d) ℂ) :
    cpoly (kinPoly p) = kinPoly (cpoly p) := by

  simp only [kinPoly, cpoly_neg, cpoly_sum, cpoly_coreD]
