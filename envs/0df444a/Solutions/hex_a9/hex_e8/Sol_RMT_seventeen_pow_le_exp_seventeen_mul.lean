-- Prove2me | solution 1 for RMT.seventeen_pow_le_exp_seventeen_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:29:54.711393+00:00
-- url     : https://prove2.me/submissions/85c49e7f-0269-40cb-be7a-2eb0b0942eeb

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution (d : ℕ) :
    (17 : ℝ) ^ d ≤ exp (17 * (d : ℝ)) := by
  have h17 : (17 : ℝ) ≤ exp 17 := by
    calc
      (17 : ℝ) ≤ 17 + 1 := by norm_num
      _ ≤ exp 17 := by simpa [add_comm] using Real.add_one_le_exp 17
  induction d with
  | zero =>
      simp
  | succ d ih =>
      calc
        (17 : ℝ) ^ (d + 1) = (17 : ℝ) ^ d * 17 := by rw [pow_succ]
        _ ≤ exp (17 * (d : ℝ)) * exp 17 :=
          mul_le_mul ih h17 (by norm_num : (0 : ℝ) ≤ 17) (le_of_lt (exp_pos _))
        _ = exp (17 * (d : ℝ) + 17) := by rw [← exp_add]
        _ = exp (17 * ((d + 1 : ℕ) : ℝ)) := by
          congr 1
          norm_num [Nat.cast_add]
          ring
end RMT
