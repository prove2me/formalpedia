-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.base_sizes2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:41:06.311033+00:00
-- url     : https://prove2.me/submissions/46ce6a42-6784-4b6a-be8d-86ac96488b8c

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_b7.hex_36.Thm_Formalism_MainNotions_flipTwoThree_base_sizes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (hX : L.sc.x ≤ L.sc.X') :
    (D.R.N D.R.m : ℝ) ≤ L.sc.w'' D.R.n ∧ L.sc.w'' D.R.n ≤ L.sc.b' / L.sc.x ∧ L.sc.b' ≤ L.sc.b := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := base_sizes P
  have hx := L.sc.one_lt_alt
  have hm2 : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  have hn1 : (1 : ℝ) ≤ D.R.n := by
    have : 1 ≤ D.R.n := D.R.ord_pos
    exact_mod_cast this
  have hN0 : (0 : ℝ) ≤ D.R.N D.R.m := Nat.cast_nonneg _
  have hNW : (D.R.N D.R.m : ℝ) ≤ L.sc.w'' D.R.n := by
    refine le_trans ?_ s1
    exact le_mul_of_one_le_right hN0 (one_le_pow₀ (by linarith))
  have hW0 : 0 ≤ L.sc.w'' D.R.n := le_trans hN0 hNW
  have hb0 : 0 < L.sc.b := Real.exp_pos _
  refine ⟨hNW, ?_, ?_⟩
  · rw [s5, le_div_iff₀ (by linarith)]
    nlinarith
  · unfold Scale.b' Scale.a
    rw [div_le_iff₀ (show 0 < L.sc.X' from Real.exp_pos _)]
    nlinarith
end Formalism.MainNotions.flipTwoThree
