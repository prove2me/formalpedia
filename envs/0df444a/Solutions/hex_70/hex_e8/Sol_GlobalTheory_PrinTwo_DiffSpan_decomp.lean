-- Prove2me | solution 1 for GlobalTheory.PrinTwo.DiffSpan.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:22:34.775984+00:00
-- url     : https://prove2.me/submissions/ad9feffa-0a56-435c-870a-f23868832e6a

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_43.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BallIndicatorSmallerBallsSumStatement
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferenceSpanLeStableSubspace
import Theorems.hex_df.hex_97.Thm_GlobalTheory_T_ball_indicator_smaller_balls_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.DiffSpan
open GlobalTheory.PrinTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo.DiffSpan
theorem _root_.solution (s S : kˣ) (h : valuation k (s : k) ≤ valuation k (S : k)) :
    ∃ T : Finset k, T.Nonempty ∧ (∀ t ∈ T, valuation k t ≤ valuation k (S : k)) ∧
      ∀ c x : k, (ball c S).indicator (1 : k → ℂ) x = ∑ t ∈ T, (ball (c + t) s).indicator 1 x :=
  GlobalTheory.T.ball_indicator_smaller_balls_sum k s S h
end GlobalTheory.PrinTwo.DiffSpan
