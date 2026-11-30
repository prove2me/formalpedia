-- Prove2me | solution 1 for BookProof.HermiteExpWall.l2_gaussPoly_sq
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T00:10:36.797005+00:00
-- url     : https://prove2.me/submissions/68b09349-5e1d-4e4d-b950-7c2faf3ea613

-- Generated from ChapterHermiteExpWall.lean — solution of BookProof.HermiteExpWall.l2_gaussPoly_sq
import Mathlib
import Definitions.hex_0c.hex_a3.Def_ChapterHermiteExpWall
import Theorems.hex_bd.hex_f0.Thm_BookProof_HermiteExpWall_integral_gaussPoly_sq
import Theorems.hex_f4.hex_81.Thm_BookProof_HermiteExpWall_gint_self_nonneg
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
open BookProof.HermiteExpWall




open MeasureTheory Polynomial
open BookProof.HermiteCore BookProof.Starobinsky BookProof.QgHermiteCore
open BookProof.HermiteProductCore
open BookProof.HermiteCore
open BookProof.QgHermiteCore

noncomputable section

set_option maxHeartbeats 1000000 in

theorem solution (q : Polynomial ℝ) : l2 (gaussPoly q) ^ 2 = gint (q * q) := by
  rw [l2, Real.sq_sqrt (by rw [integral_gaussPoly_sq]; exact gint_self_nonneg q)]
  exact integral_gaussPoly_sq q
