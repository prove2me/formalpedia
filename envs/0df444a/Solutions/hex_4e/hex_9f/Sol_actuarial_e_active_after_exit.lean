-- Prove2me | solution 1 for actuarial_e_active_after_exit
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T12:10:36.917593+00:00
-- url     : https://prove2.me/submissions/3bfa0e13-9b13-4c5e-8f21-e0e1a3f19bb1

import Mathlib
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_ce.hex_ed.Def_actuarial_e_active

open ActuarialDeathE

theorem solution (h e i : ℕ) (hi : e ≤ i) : active h e i = 0 := by
  simp only [ActuarialDeathE.active, ActuarialJointD.alive, ActuarialJointD.dead, ActuarialJointD.expect, ActuarialJointD.mass, ActuarialJointD.onlyY, ActuarialJointD.valid]; split_ifs <;> simp_all <;> linarith
