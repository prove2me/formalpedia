-- Prove2me | solution 1 for BlockCycleRotation.Outt_zero
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-09-05T11:56:50.576395+00:00
-- url     : https://prove2.me/submissions/79000cf0-6cab-457f-8355-306c64060318

import Definitions.hex_5c.hex_2c.Def_BlockCycleRotation_Algorithm
import Definitions.hex_a6.hex_b5.Def_BlockCycleRotation_Continuant
import Definitions.hex_ac.hex_e9.Def_BlockCycleRotation_Euclid
import Definitions.hex_62.hex_3c.Def_BlockCycleRotation_ExpSum
import Definitions.hex_a7.hex_e4.Def_BlockCycleRotation_Theorem10
import Mathlib

open Finset Real Filter Topology MeasureTheory BoxIntegral
open scoped ENNReal

namespace BlockCycleRotation

@[simp]
theorem remSum_zero (n : ℕ) : remSum n 0 = 0 := by
  rw [remSum]; simp

@[simp]
theorem norm_e (θ : ℝ) : ‖e θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

@[simp]
theorem norm_e_pow (θ : ℝ) (n : ℕ) : ‖e θ ^ n‖ = 1 := by
  rw [norm_pow, norm_e, one_pow]

@[simp]
theorem cost_zero (n : ℕ) : cost n 0 = 0 := by
  rw [cost]; simp

@[simp]
theorem finalSeg_zero (n : ℕ) : finalSeg n 0 = n := by
  rw [finalSeg]; simp

@[simp]
theorem e_zero : e 0 = 1 := by simp [e]

@[simp] theorem K_nil : K [] = 1 := rfl

@[simp] theorem K_singleton (c : ℕ) : K [c] = c := rfl

@[simp] theorem cf_zero (a : ℕ) : cf a 0 = [] := by rw [cf]; simp

end BlockCycleRotation

open BlockCycleRotation in
theorem solution : Outt 0 = 0:= by simp [Outt]
