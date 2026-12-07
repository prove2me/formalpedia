-- Prove2me | solution 2 for actuarial_d_x_second_swap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:30:57.30848+00:00
-- url     : https://prove2.me/submissions/70211160-edea-4288-a3ef-0f9b56ebb163

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_f4.hex_bf.Def_actuarial_d_firstPath
import Definitions.hex_4b.hex_e9.Def_actuarial_d_secondPath
import Definitions.hex_ed.hex_34.Def_actuarial_d_xFirstPath
import Definitions.hex_db.hex_9b.Def_actuarial_d_yFirstPath
import Definitions.hex_e1.hex_e9.Def_actuarial_d_xSecondPath
import Definitions.hex_21.hex_5d.Def_actuarial_d_ySecondPath
import Definitions.hex_34.hex_a5.Def_actuarial_d_tiePath

open ActuarialJointD
theorem solution (h i j : ℕ) (d : ℕ → ℝ) : xSecondPath h d i j = ySecondPath h d j i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
