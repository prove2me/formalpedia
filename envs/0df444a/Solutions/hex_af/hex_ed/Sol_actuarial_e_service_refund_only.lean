-- Prove2me | solution 1 for actuarial_e_service_refund_only
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T13:09:36.657541+00:00
-- url     : https://prove2.me/submissions/d542d60b-883d-45e9-a29a-6bf57c995534

import Mathlib
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_d7.hex_52.Def_actuarial_e_serviceBundle

open ActuarialDeathE

theorem solution (k : ℝ) (salary accrued contributions : ℕ → ℝ) (t : ℕ) : serviceBundle k salary accrued contributions false false true t = contributions t := by
  simp only [ActuarialDeathE.salaryMultiple, ActuarialDeathE.serviceBundle, ActuarialJointD.alive, ActuarialJointD.dead, ActuarialJointD.expect, ActuarialJointD.mass, ActuarialJointD.onlyY, ActuarialJointD.valid, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
