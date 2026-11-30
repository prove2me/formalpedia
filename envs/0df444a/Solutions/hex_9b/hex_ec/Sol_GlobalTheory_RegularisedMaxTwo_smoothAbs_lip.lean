-- Prove2me | solution 1 for GlobalTheory.RegularisedMaxTwo.smoothAbs_lip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:35:55.896513+00:00
-- url     : https://prove2.me/submissions/05d4b7b4-94ee-4ac7-b039-0f240eac841c

import Mathlib
import Definitions.hex_bd.hex_d9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_RegMaxA
import Definitions.hex_f0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAbsOfLeAbs
import Theorems.hex_21.hex_b0.Thm_ReciprocityTheory_L2DbarEstimates_Y_rmRho_lip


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
theorem _root_.solution {η : ℝ} (hη : 0 < η) (s t : ℝ) :
    |smoothAbs η s - smoothAbs η t| ≤ |s - t| := by
  have h2 : 0 < 2 * η := by linarith
  rw [show smoothAbs η s - smoothAbs η t = 2 * η * (rmRho (s / (2 * η)) - rmRho (t / (2 * η))) by
    unfold smoothAbs; ring, abs_mul, abs_of_pos h2]
  calc 2 * η * |rmRho (s / (2 * η)) - rmRho (t / (2 * η))|
      ≤ 2 * η * |s / (2 * η) - t / (2 * η)| := mul_le_mul_of_nonneg_left (rmRho_lip _ _) h2.le
    _ = |s - t| := by rw [← sub_div, abs_div, abs_of_pos h2]; field_simp
end GlobalTheory.RegularisedMaxTwo
