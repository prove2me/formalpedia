-- Prove2me | solution 1 for GlobalTheory.RegularisedMaxTwo.regMaxTwo_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:36:13.047139+00:00
-- url     : https://prove2.me/submissions/622a04c8-3131-4011-bffd-188c1c249ed7

import Mathlib
import Definitions.hex_bd.hex_d9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_RegMaxA
import Definitions.hex_f0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAbsOfLeAbs
import Theorems.hex_63.hex_97.Thm_ReciprocityTheory_L2DbarEstimates_Y_rmRho_contDiff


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
theorem _root_.solution (η : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (regMaxTwo η) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (smoothAbs η) := by
    unfold smoothAbs
    exact contDiff_const.mul (rmRho_contDiff.comp (contDiff_id.div_const _))
  unfold regMaxTwo
  exact ((contDiff_fst.add contDiff_snd).div_const _).add
    ((hs.comp (contDiff_fst.sub contDiff_snd)).div_const _)
end GlobalTheory.RegularisedMaxTwo
