-- Prove2me | solution 2 for actuarial_f_compound_at_base
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:25.961333+00:00
-- url     : https://prove2.me/submissions/1b2e7749-02db-4847-a1dc-fdb1aee610d1

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_a2.hex_0d.Def_actuarial_f_compoundGrowth

open ActuarialUnderpinsF
theorem solution (r : ℕ → ℝ) :
    compoundGrowth r 0 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
