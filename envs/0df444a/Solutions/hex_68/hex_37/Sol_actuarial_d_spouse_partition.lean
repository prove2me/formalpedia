-- Prove2me | solution 1 for actuarial_d_spouse_partition
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-10-13T09:50:53.766068+00:00
-- url     : https://prove2.me/submissions/1138e873-7bdc-41d1-b914-86d8987eb133

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_3e.hex_32.Def_actuarial_d_dead
import Definitions.hex_5b.hex_cd.Def_actuarial_d_both
import Definitions.hex_03.hex_8b.Def_actuarial_d_onlyX
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_1f.hex_f5.Def_actuarial_d_neither
import Definitions.hex_ad.hex_02.Def_actuarial_d_last

open ActuarialJointD

theorem solution (i j t : ℕ) : alive j t = both i j t + onlyY i j t := by
  simp only [both, onlyY, dead, alive]
  by_cases hi : t ≤ i <;> by_cases hj : t ≤ j <;> simp [hi, hj]

