-- Prove2me | solution 1 for actuarial_e_spouse_ineligible_before_death
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T13:21:15.122989+00:00
-- url     : https://prove2.me/submissions/b60ce07a-a20a-4473-a7bf-685570793a1c

import Mathlib
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_6a.hex_4f.Def_actuarial_e_spousePayment

open ActuarialDeathE

theorem solution (h e r g i j t : ℕ) (a b c increase : ℕ → ℝ) (ht : t ≤ i + 1) : spousePayment h e r g i j t a b c increase false = 0 := by
  unfold spousePayment spouseDue
  rw [if_neg (by omega)]; ring
