-- Prove2me | solution 1 for actuarial_e_spouse_immediate_on_settlement
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T20:31:33.889852+00:00
-- url     : https://prove2.me/submissions/6160960b-2e72-45f4-87e9-aac64cf63849

import Mathlib
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_a7.hex_fd.Def_actuarial_e_spouseDueImmediate

open ActuarialDeathE



theorem solution (i j : ℕ) (hj : i < j) : spouseDueImmediate i j (i + 1) = 1 := by
  unfold spouseDueImmediate ActuarialJointD.onlyY ActuarialJointD.dead ActuarialJointD.alive
  rw [if_neg (by omega), if_pos (by omega)]
  norm_num

