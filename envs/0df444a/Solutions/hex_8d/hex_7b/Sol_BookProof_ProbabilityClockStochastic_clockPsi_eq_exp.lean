-- Prove2me | solution 1 for BookProof.ProbabilityClockStochastic.clockPsi_eq_exp
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T08:07:31.335315+00:00
-- url     : https://prove2.me/submissions/1cf1dedb-83e7-41da-8a79-82e961c5278f

-- Generated from ChapterProbabilityClockStochastic.lean — solution of BookProof.ProbabilityClockStochastic.clockPsi_eq_exp
import Mathlib
import Definitions.hex_00.hex_2b.Def_ChapterProbabilityClockStochastic
import Theorems.hex_1d.hex_b0.Thm_BookProof_ProbabilityClockStochastic_rotMat_eq_exp
import Definitions.hex_88.hex_b5.Def_ChapterEulerDensityMatrix
import Definitions.hex_9a.hex_df.Def_ChapterEulerGenericDensity
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
open BookProof.ProbabilityClockStochastic




open Matrix
open scoped Norms.Operator

set_option maxHeartbeats 1000000 in
theorem solution (t : ℝ) :
    (NormedSpace.exp (t • Jgen)).mulVec ![1, 0] = clockPsi t := by

  rw [rotMat_eq_exp]
  funext i
  fin_cases i <;>
    simp [rotMat, clockPsi, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
