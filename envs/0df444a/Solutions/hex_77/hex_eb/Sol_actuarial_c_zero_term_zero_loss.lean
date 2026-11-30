-- Prove2me | solution 1 for actuarial_c_zero_term_zero_loss
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-10-13T09:42:36.428236+00:00
-- url     : https://prove2.me/submissions/fc131dd0-2c80-4c97-b59d-0968ec40396f

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_cf.hex_73.Def_actuarial_c_alive
import Definitions.hex_01.hex_6d.Def_actuarial_c_death
import Definitions.hex_e3.hex_93.Def_actuarial_c_termPath
import Definitions.hex_6f.hex_7c.Def_actuarial_c_premiumPath
import Definitions.hex_de.hex_dc.Def_actuarial_c_lossPath
import Definitions.hex_47.hex_87.Def_actuarial_c_expectedLoss

open ActuarialAssurances

theorem solution (h : ℕ) (v : ℝ) (b p : ℕ → ℝ) : expectedLoss h 0 v 0 b p=0 := by
  simp [expectedLoss, lossPath, premiumPath, alive, termPath, death]
