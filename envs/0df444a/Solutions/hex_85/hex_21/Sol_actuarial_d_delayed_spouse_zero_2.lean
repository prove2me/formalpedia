-- Prove2me | solution 2 for actuarial_d_delayed_spouse_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:04:14.919188+00:00
-- url     : https://prove2.me/submissions/eb646ff8-9408-41c4-8a38-11dabf8c85b9

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_6a.hex_7a.Def_actuarial_d_delayedSpouse
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY

open ActuarialJointD
theorem solution (i j t : ℕ) : delayedSpouse 0 i j t = onlyY i j t := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
