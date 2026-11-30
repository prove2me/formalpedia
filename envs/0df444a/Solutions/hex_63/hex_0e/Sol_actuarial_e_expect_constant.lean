-- Prove2me | solution 1 for actuarial_e_expect_constant
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T13:06:36.480722+00:00
-- url     : https://prove2.me/submissions/f47b219d-d257-41e5-886d-c303a456310f

import Mathlib
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_fb.hex_ab.Def_actuarial_e_validLaw
import Definitions.hex_32.hex_40.Def_actuarial_e_expect

open ActuarialDeathE

theorem solution (h : ℕ) (p : ℕ → ℕ → ℝ) (k : ℝ) (hp : validLaw h p) : expect h p (fun i j => k) = k := by
  obtain ⟨-, hm⟩ := hp
  unfold ActuarialJointD.mass at hm
  unfold ActuarialDeathE.expect ActuarialJointD.expect
  simp_rw [← Finset.sum_mul]
  rw [hm, one_mul]
