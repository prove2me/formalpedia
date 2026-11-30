-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.base_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:59:31.86166+00:00
-- url     : https://prove2.me/submissions/77097874-a471-43db-ba56-4e41cd41bef1

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound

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
theorem _root_.solution {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) :
    (D.R.N D.R.m : ℝ) * (D.R.m : ℝ) ^ 12 ≤ L.sc.w'' D.R.n ∧ L.etaSz ≤ L.sc.w'' D.R.n ∧
    L.Sc ≤ L.sc.w'' D.R.n ∧ (D.R.m : ℝ) * D.R.t ≤ L.sc.w'' D.R.n ∧
    L.sc.b' = L.sc.x * D.R.n * L.sc.w'' D.R.n ∧ 1 ≤ L.etaSz ∧ 0 < L.sc.b' := by
  have hm2 : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  have ht1 : (1 : ℝ) ≤ D.R.t := by
    have := D.R.three_m_lt_t
    have := D.R.two_le_m
    exact_mod_cast (by omega : 1 ≤ D.R.t)
  have hk1 : (1 : ℝ) ≤ D.R.k := by
    have := D.R.m_add_three_le_k
    exact_mod_cast (by omega : 1 ≤ D.R.k)
  have hn1 : (1 : ℝ) ≤ D.R.n := by
    have : 1 ≤ D.R.n := D.R.ord_pos
    exact_mod_cast this
  have hx := L.sc.one_lt_alt
  have hη : 1 ≤ L.etaSz := le_trans ht1 P.t_le_eta
  have hN0 : (0 : ℝ) ≤ D.R.N D.R.m := Nat.cast_nonneg _
  have h1 := P.h0_ge.2.2.2.2.2.2.2.2.1
  unfold LevelStarExponents.h0 at h1
  rw [le_div_iff₀ (by linarith)] at h1
  have h2 := P.mteta
  have hb' : 0 < L.sc.b' := by
    unfold Scale.b' Scale.a Scale.X' Scale.b
    have : 0 < L.sc.x := by linarith
    positivity
  have hmη : (D.R.m : ℝ) * L.etaSz ≤ L.sc.w'' D.R.n := by
    refine le_trans ?_ h2
    have : 0 ≤ (D.R.m : ℝ) * L.etaSz * D.R.t := by positivity
    nlinarith
  have hW0 : 0 ≤ L.sc.w'' D.R.n := le_trans (by positivity) hmη
  refine ⟨?_, ?_, ?_, ?_, ?_, hη, hb'⟩
  · calc (D.R.N D.R.m : ℝ) * (D.R.m : ℝ) ^ 12 = (D.R.m : ℝ) * ((D.R.N D.R.m : ℝ) * (D.R.m : ℝ) ^ 10 * D.R.m) := by ring
      _ ≤ (D.R.m : ℝ) * L.etaSz := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ _ := hmη
  · nlinarith
  · have := P.kS_le
    have hS := L.Sc_pos
    nlinarith
  · refine le_trans ?_ h2
    have : (D.R.m : ℝ) * D.R.t ≤ (D.R.m : ℝ) * ((D.R.t : ℝ) + 1) := by nlinarith
    have h3 : 0 ≤ (D.R.m : ℝ) * ((D.R.t : ℝ) + 1) := by positivity
    nlinarith
  · unfold Scale.w''
    field_simp
end Formalism.MainNotions.flipTwoThree
