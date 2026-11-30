-- Prove2me | solution 1 for actuarial_e_death_partition
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T12:14:02.871366+00:00
-- url     : https://prove2.me/submissions/ea402e29-604c-4d50-ad6e-3556322136ff

import Mathlib
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_ce.hex_ed.Def_actuarial_e_active
import Definitions.hex_1e.hex_97.Def_actuarial_e_deferred
import Definitions.hex_79.hex_a9.Def_actuarial_e_retired

open ActuarialDeathE

theorem solution (h e r i : ℕ) (her : e ≤ r) (hi : i < h) : active h e i + deferred h e r i + retired h r i = 1 := by
  simp only [ActuarialDeathE.active, ActuarialDeathE.deferred, ActuarialDeathE.retired, ActuarialJointD.alive, ActuarialJointD.dead, ActuarialJointD.expect, ActuarialJointD.mass, ActuarialJointD.onlyY, ActuarialJointD.valid]; split_ifs <;> simp_all <;> linarith
