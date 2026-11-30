-- Prove2me | solution 1 for PositivityTheory.RgHe3.positive_negative_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:49:58.23549+00:00
-- url     : https://prove2.me/submissions/f52a3ff1-1015-4481-b102-fb8cffacc8cd

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_f3.hex_cf.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_PositiveNegativeWeights_PositiveNegativeHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
namespace PositivityTheory.RgHe3
theorem _root_.solution : PosNeg := by
  intro H _ _ _ a ha
  refine ⟨cfc (fun x : ℝ => max x 0) a, cfc (fun x : ℝ => max (-x) 0) a, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← cfc_sub (fun x : ℝ => max x 0) (fun x : ℝ => max (-x) 0) a]
    conv_lhs => rw [← cfc_id' ℝ a]
    refine cfc_congr fun x _ => ?_
    exact (max_zero_sub_eq_self x).symm
  · rw [← cfc_mul (fun x : ℝ => max (-x) 0) (fun x : ℝ => max x 0) a]
    rw [← cfc_zero ℝ a]
    refine cfc_congr fun x _ => ?_
    rcases le_total x 0 with h | h
    · simp [max_eq_right h]
    · simp [max_eq_right (neg_nonpos.mpr h)]
  · intro x
    have hp : 0 ≤ cfc (fun x : ℝ => max x 0) a := cfc_nonneg fun y _ => le_max_right _ _
    exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hp).re_inner_nonneg_left x
  · intro x
    have hm : 0 ≤ cfc (fun x : ℝ => max (-x) 0) a := cfc_nonneg fun y _ => le_max_right _ _
    exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hm).re_inner_nonneg_left x
  · intro S hS
    exact ⟨hS.cfc_real _, hS.cfc_real _⟩
end PositivityTheory.RgHe3
