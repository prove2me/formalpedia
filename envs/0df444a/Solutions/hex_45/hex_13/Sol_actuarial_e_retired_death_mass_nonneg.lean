-- Prove2me | solution 1 for actuarial_e_retired_death_mass_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T20:31:12.051601+00:00
-- url     : https://prove2.me/submissions/cef6a8bf-e1b6-4335-81f0-360a2274cca2

import Mathlib
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_fb.hex_ab.Def_actuarial_e_validLaw
import Definitions.hex_33.hex_93.Def_actuarial_e_retiredDeathMass

open ActuarialDeathE



theorem solution (h r : ℕ) (p : ℕ → ℕ → ℝ) (hp : validLaw h p) : 0 ≤ retiredDeathMass h r p := by
  unfold retiredDeathMass expect ActuarialJointD.expect
  obtain ⟨hp0, _⟩ := hp
  apply Finset.sum_nonneg; intro i hi
  apply Finset.sum_nonneg; intro j hj
  apply mul_nonneg (hp0 i hi j hj)
  unfold retired; dsimp only; split_ifs <;> norm_num

