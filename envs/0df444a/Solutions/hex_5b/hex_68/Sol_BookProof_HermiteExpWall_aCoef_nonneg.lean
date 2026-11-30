-- Prove2me | solution 1 for BookProof.HermiteExpWall.aCoef_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T06:21:06.191901+00:00
-- url     : https://prove2.me/submissions/e8a70960-9cf3-4b3c-9558-2106d7e390f3

-- Generated from ChapterHermiteExpWall.lean — solution of BookProof.HermiteExpWall.aCoef_nonneg
import Mathlib
import Definitions.hex_0c.hex_a3.Def_ChapterHermiteExpWall
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.HermiteExpWall




open MeasureTheory Polynomial
open BookProof.HermiteCore BookProof.Starobinsky BookProof.QgHermiteCore
open BookProof.HermiteProductCore

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution (m : ℕ) : 0 ≤ aCoef m := by
    unfold aCoef; positivity

