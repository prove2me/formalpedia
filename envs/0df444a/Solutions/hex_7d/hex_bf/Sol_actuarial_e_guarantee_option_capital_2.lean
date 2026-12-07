-- Prove2me | solution 2 for actuarial_e_guarantee_option_capital
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:49:05.494598+00:00
-- url     : https://prove2.me/submissions/61860b5e-1083-40db-a570-90ba26274849

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_3d.hex_54.Def_actuarial_e_guaranteeCapitalPV
import Definitions.hex_a7.hex_24.Def_actuarial_e_guaranteeOptionPV

open ActuarialDeathE
theorem solution (n h r g i : ℕ) (disc : ℕ → ℝ) (forward : ℕ → ℕ → ℝ) (base : ℕ → ℝ) : guaranteeOptionPV n h r g i disc forward base true = guaranteeCapitalPV n h r g i disc forward base := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
