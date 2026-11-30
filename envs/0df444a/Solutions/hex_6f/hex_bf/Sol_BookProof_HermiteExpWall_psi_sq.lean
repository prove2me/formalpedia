-- Prove2me | solution 1 for BookProof.HermiteExpWall.psi_sq
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T15:03:50.82575+00:00
-- url     : https://prove2.me/submissions/48b27940-8d4c-4720-bb55-1d17b733c856

-- Generated from ChapterHermiteExpWall.lean — solution of BookProof.HermiteExpWall.psi_sq
import Mathlib
import Definitions.hex_0c.hex_a3.Def_ChapterHermiteExpWall
import Theorems.hex_f5.hex_23.Thm_BookProof_HermiteExpWall_psi_apply
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_c4.hex_8b.Def_ChapterGhostField
open BookProof.HermiteExpWall




open MeasureTheory Polynomial
open BookProof.HermiteCore BookProof.Starobinsky BookProof.QgHermiteCore
open BookProof.HermiteProductCore
open BookProof.GhostField
open BookProof.HermiteCore

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution (N : ℕ) (x : ℝ) : psi N x ^ 2 = x ^ (2 * N) * gaussW x := by

  rw [psi_apply, mul_pow, ← gaussH_sq, pow_mul]
  ring_nf
