-- Prove2me | solution 2 for actuarial_d_guarantee_free_value
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:11:28.406483+00:00
-- url     : https://prove2.me/submissions/faea462e-8ea5-45d0-b0a3-3c5cc730eb22

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_dc.hex_01.Def_actuarial_d_guaranteeDelayValue
import Definitions.hex_ee.hex_00.Def_actuarial_d_annMemberSpouse

open ActuarialJointD
theorem solution (h n : ℕ) (p : ℕ → ℕ → ℝ) (d b : ℕ → ℝ) (rho : ℝ) : guaranteeDelayValue h n 0 p d b rho = annMemberSpouse h n p d b rho := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
