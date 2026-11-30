-- Prove2me | solution 1 for actuarial_e_retired_event_lump
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T13:17:47.837776+00:00
-- url     : https://prove2.me/submissions/bf65d94d-7d2e-47af-8af7-674b818a54f6

import Mathlib
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_cf.hex_f8.Def_actuarial_e_regimeLump

open ActuarialDeathE

theorem solution (h e r i : ℕ) (service defer retire : ℕ → ℝ) (he : e ≤ r) (hi : i < h) (hr : r ≤ i) : regimeLump h e r i service defer retire = retire (i + 1) := by
  unfold regimeLump active deferred retired
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨hi, hr⟩]
  ring
