-- Prove2me | solution 1 for GlobalTheory.RegularisedMaxTwo.smoothAbs_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:35:53.674104+00:00
-- url     : https://prove2.me/submissions/cc95d32a-2cab-4468-ac22-14f122a2f017

import Mathlib
import Definitions.hex_bd.hex_d9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_RegMaxA
import Definitions.hex_f0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAbsOfLeAbs
import Theorems.hex_87.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Y_rmRho_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.RegularisedMaxTwo
open ReciprocityTheory.L2DbarEstimates.Y
noncomputable section
namespace GlobalTheory.RegularisedMaxTwo
theorem _root_.solution {η : ℝ} (hη : 0 < η) (x : ℝ) :
    |x| ≤ smoothAbs η x ∧ smoothAbs η x ≤ |x| + 2 * η := by
  have h2 : 0 < 2 * η := by linarith
  have h := rmRho_bounds (x / (2 * η))
  rw [abs_div, abs_of_pos h2] at h
  have e : 2 * η * (|x| / (2 * η)) = |x| := by field_simp
  unfold smoothAbs
  constructor
  · have := mul_le_mul_of_nonneg_left h.1 h2.le
    rw [e] at this; exact this
  · have := mul_le_mul_of_nonneg_left h.2 h2.le
    rw [mul_add, e, mul_one] at this; exact this
end GlobalTheory.RegularisedMaxTwo
