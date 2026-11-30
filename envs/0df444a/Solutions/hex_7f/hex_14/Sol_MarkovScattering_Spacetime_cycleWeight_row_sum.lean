-- Prove2me | solution 1 for MarkovScattering.Spacetime.cycleWeight_row_sum
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:24:55.41397+00:00
-- url     : https://prove2.me/submissions/753493c7-0633-4255-98b5-cd328804b846

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic

namespace MarkovScattering.Spacetime
noncomputable section
open scoped BigOperators
theorem _root_.solution (n : ℕ) [NeZero n] (η : ℝ) (x : ZMod n) :
    ∑ y : ZMod n, cycleWeight n η x y = cycleEnergy η := by
  classical
  simp [cycleWeight, cycleEnergy, Finset.sum_add_distrib]
end
end MarkovScattering.Spacetime
