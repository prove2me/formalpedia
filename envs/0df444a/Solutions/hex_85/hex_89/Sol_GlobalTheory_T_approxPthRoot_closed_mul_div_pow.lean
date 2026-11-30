-- Prove2me | solution 1 for GlobalTheory.T.approxPthRoot_closed_mul_div_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:48:22.476137+00:00
-- url     : https://prove2.me/submissions/98f17644-00d1-403b-8b56-7bf4d09adc88

import Mathlib
import Definitions.hex_f0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApproxPthRootClosedMulDivPow
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_93.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApproxPthRootClosedMulDivPowStatement
import Theorems.hex_b4.hex_c4.Thm_GlobalTheory_AlmostEt_approxRoot_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ) (F : Subfield L) (θ : ℝ≥0), θ < 1 → ∀ u u' : L, (∃ w ∈ F, v (u - w ^ p) ≤ θ * v u) → (∃ w ∈ F, v (u' - w ^ p) ≤ θ * v u') → (∃ w ∈ F, v (u * u' - w ^ p) ≤ θ * v (u * u')) ∧ (u' ≠ 0 → ∃ w ∈ F, v (u / u' - w ^ p) ≤ θ * v (u / u')) ∧ ∀ k : ℕ, ∃ w ∈ F, v (u ^ k - w ^ p) ≤ θ * v (u ^ k) := by
  first | exact @GlobalTheory.AlmostEt.approxRoot_closed | exact GlobalTheory.AlmostEt.approxRoot_closed | (intros; apply GlobalTheory.AlmostEt.approxRoot_closed <;> assumption)
end _root_.GlobalTheory.T
