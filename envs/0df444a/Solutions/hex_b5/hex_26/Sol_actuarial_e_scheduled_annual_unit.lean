-- Prove2me | solution 1 for actuarial_e_scheduled_annual_unit
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T13:18:26.63233+00:00
-- url     : https://prove2.me/submissions/205ec68a-26b9-402a-87f0-2ef2870146db

import Mathlib
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_11.hex_ba.Def_actuarial_e_scheduled

open ActuarialDeathE

theorem solution (t : ℕ) : scheduled 1 t = 1 := by
  unfold scheduled
  rw [if_pos ⟨Nat.one_pos, Nat.mod_one t⟩]
