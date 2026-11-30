-- Prove2me | solution 1 for actuarial_e_deathEPV_disjoint_sum
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T18:41:02.858564+00:00
-- url     : https://prove2.me/submissions/3a5607d9-f880-4ac3-8356-d8b0c29f4405

import Mathlib
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_91.hex_bd.Def_actuarial_e_deathEPV

open ActuarialDeathE

theorem solution (h e r : ℕ) (p : ℕ → ℕ → ℝ) (disc service defer retire : ℕ → ℝ) : deathEPV h e r p disc service defer retire = deathEPV h e r p disc service (fun t => 0) (fun t => 0) + deathEPV h e r p disc (fun t => 0) defer (fun t => 0) + deathEPV h e r p disc (fun t => 0) (fun t => 0) retire := by
  unfold deathEPV expect ActuarialJointD.expect
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold deathPV regimeLump
  ring
