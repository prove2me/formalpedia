-- Prove2me | solution 1 for GlobalTheory.RowChoice.le_norm_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:36:15.918091+00:00
-- url     : https://prove2.me/submissions/5188f58f-bbeb-4308-a1c2-c4f67691f7ad

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_47.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCharacterUniformlyAwayFromOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
open GlobalTheory GlobalTheory.RowChoice
namespace GlobalTheory.RowChoice
theorem _root_.solution {e : ℂ} {s c : ℝ} (he : ‖e‖ = Real.exp (-(2 * π * s)))
    (hs : c ≤ |s|) : 1 - Real.exp (-(2 * π * c)) ≤ ‖e - 1‖ := by
  have h1 : |‖e‖ - ‖(1 : ℂ)‖| ≤ ‖e - 1‖ := abs_norm_sub_norm_le e 1
  rw [norm_one] at h1
  rcases le_abs'.mp hs with h | h
  · have h3 : 2 * π * c ≤ ‖e‖ - 1 := by
      rw [he]
      have := Real.add_one_le_exp (-(2 * π * s))
      nlinarith [Real.pi_pos]
    have h2 : 1 - Real.exp (-(2 * π * c)) ≤ 2 * π * c := by
      linarith [Real.add_one_le_exp (-(2 * π * c))]
    linarith [le_abs_self (‖e‖ - 1)]
  · have h3 : ‖e‖ ≤ Real.exp (-(2 * π * c)) := by
      rw [he]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    linarith [neg_abs_le (‖e‖ - 1)]
end GlobalTheory.RowChoice
