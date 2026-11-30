-- Prove2me | solution 1 for GlobalTheory.RegularisedMaxTwo.smoothAbs_of_le_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:36:00.760606+00:00
-- url     : https://prove2.me/submissions/de71f004-5055-4ef8-b0e2-0851ceadf515

import Mathlib
import Definitions.hex_bd.hex_d9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_RegMaxA
import Definitions.hex_f0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAbsOfLeAbs
import Theorems.hex_cd.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_Y_rmRho_of_abs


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
theorem _root_.solution {η : ℝ} (hη : 0 < η) {x : ℝ} (hx : 2 * η ≤ |x|) :
    smoothAbs η x = |x| := by
  have h2 : 0 < 2 * η := by linarith
  have h : 1 / 2 ≤ |x / (2 * η)| := by
    rw [abs_div, abs_of_pos h2, le_div_iff₀ h2]; linarith
  unfold smoothAbs
  rw [rmRho_of_abs _ h, abs_div, abs_of_pos h2]
  field_simp
end GlobalTheory.RegularisedMaxTwo
