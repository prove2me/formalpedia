-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.nums_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:23:13.210164+00:00
-- url     : https://prove2.me/submissions/ddea49b0-4a05-4e1f-9b12-9455d1517af0

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_b7.hex_36.Thm_Formalism_MainNotions_flipTwoThree_base_sizes
import Theorems.hex_e5.hex_00.Thm_Formalism_MainNotions_flipTwoThree_five_le_k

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
theorem _root_.solution {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (hn3 : (3 : ℝ) ≤ D.R.n) :
    1 ≤ L.Sc ∧ L.Sc + L.etaSz + D.R.m * D.R.t ≤ L.sc.b' / L.sc.x := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := base_sizes P
  have hx := L.sc.one_lt_alt
  have hm2 : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  have hk5 : (5 : ℝ) ≤ D.R.k := by exact_mod_cast five_le_k D.R
  have hN1 : (1 : ℝ) ≤ D.R.N D.R.m := by
    have : 1 ≤ D.R.N D.R.m := by unfold Ranks.N; have := five_le_k D.R; omega
    exact_mod_cast this
  constructor
  · rw [L.Sc_eq]
    have h1 := P.Del_ge.2.2.2
    have h2 : (1 : ℝ) ≤ (D.R.m : ℝ) ^ 10 := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ (D.R.N D.R.m : ℝ) * (D.R.m : ℝ) ^ 10 := by nlinarith
    have h4 : (1 : ℝ) ≤ (D.s.Del : ℝ) := le_trans h3 h1
    nlinarith
  · have : L.sc.b' / L.sc.x = D.R.n * L.sc.w'' D.R.n := by
      rw [s5]
      field_simp
    rw [this]
    have hW0 : 0 ≤ L.sc.w'' D.R.n := by linarith
    have : 3 * L.sc.w'' D.R.n ≤ D.R.n * L.sc.w'' D.R.n := mul_le_mul_of_nonneg_right hn3 hW0
    linarith
end Formalism.MainNotions.flipTwoThree
