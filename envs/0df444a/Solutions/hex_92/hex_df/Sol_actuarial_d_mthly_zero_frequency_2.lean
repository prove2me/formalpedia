-- Prove2me | solution 2 for actuarial_d_mthly_zero_frequency
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:52.742486+00:00
-- url     : https://prove2.me/submissions/296ef9b3-8c39-4519-9347-35246e406145

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_22.hex_a2.Def_actuarial_d_mthlyPath

open ActuarialJointD
theorem solution (years : ℕ) (d b s : ℕ → ℝ) : mthlyPath years 0 d b s = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
