-- Prove2me | solution 1 for MarkovScattering.Spacetime.cycleWeight_add_tilt
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:41:15.30557+00:00
-- url     : https://prove2.me/submissions/0d7d5efe-768f-4bf7-898e-b08127b81d7e

import Definitions.hex_ab.hex_3a.Def_MarkovScattering_ArchiveInterface_SpacetimeCycle_d6bf1f589b7e
import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Theorems.hex_c2.hex_00.Thm_MarkovScattering_Spacetime_cycleNeighbors_ne

namespace MarkovScattering.Spacetime
noncomputable section
open scoped BigOperators
/-- Adding a rapidity parameter implements entrywise exponential displacement tilt. -/
private theorem _root_.archivePortProof (n : ℕ) (hn : 3 ≤ n) (η s : ℝ) (x y : ZMod n) :
    cycleWeight n (η + s) x y =
      Real.exp (s * cycleDisplacement n x y) * cycleWeight n η x y := by
  have h := cycleNeighbors_ne n hn x
  by_cases hp : y = x + 1
  · simp [cycleWeight, cycleDisplacement, hp, h, Real.exp_add, mul_comm]
  · by_cases hm : y = x - 1
    · simp [cycleWeight, cycleDisplacement, hm, h.symm, neg_add_rev, Real.exp_add, mul_comm]
    · simp [cycleWeight, cycleDisplacement, hp, hm]
end
end MarkovScattering.Spacetime
theorem solution :
  ∀ (n : ℕ),
    LE.le.{0} 3 n →
      ∀ (η s : ℝ) (x y : ZMod n),
        Eq.{1} (MarkovScattering.Spacetime.cycleWeight n (HAdd.hAdd.{0, 0, 0} η s) x y)
          (HMul.hMul.{0, 0, 0} (Real.exp (HMul.hMul.{0, 0, 0} s (MarkovScattering.Spacetime.cycleDisplacement n x y)))
            (MarkovScattering.Spacetime.cycleWeight n η x y)) := @archivePortProof
