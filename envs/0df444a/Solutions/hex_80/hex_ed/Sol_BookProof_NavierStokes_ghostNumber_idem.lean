-- Prove2me | solution 1 for BookProof.NavierStokes.ghostNumber_idem
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-07T17:09:18.121153+00:00
-- url     : https://prove2.me/submissions/712b6f72-eee5-403b-814b-65587f61385c

-- Generated from ChapterNavierStokes.lean — solution of BookProof.NavierStokes.ghostNumber_idem
import Mathlib
import Definitions.hex_30.hex_b2.Def_ChapterNavierStokes
import Theorems.hex_68.hex_f9.Thm_BookProof_NavierStokes_ghostNumber_eq
open BookProof.NavierStokes













open Matrix

set_option maxHeartbeats 1000000 in
theorem solution : ghostNumber * ghostNumber = ghostNumber := by

  rw [ghostNumber_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
