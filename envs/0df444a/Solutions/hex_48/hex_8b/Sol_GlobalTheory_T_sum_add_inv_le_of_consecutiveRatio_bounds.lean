-- Prove2me | solution 1 for GlobalTheory.T.sum_add_inv_le_of_consecutiveRatio_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:31:29.728176+00:00
-- url     : https://prove2.me/submissions/694983d7-4613-4c27-9a64-4111aa499b28

import Mathlib
import Definitions.hex_13.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumAddInvLeOfConsecutiveRatioBounds
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_0b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumAddInvLeOfConsecutiveRatioBoundsStatement
import Theorems.hex_a3.hex_53.Thm_GlobalTheory_RatioIneq_sum_add_inv_le_of_ratio_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology GroundTheory.Automorphic.Reduction
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (a : ℕ) (t c₁ c₂ : ℝ), 0 < t → 0 < c₁ → ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ r : Fin a → ℝ, (∀ i, 0 < r i) → (∀ i j : Fin a, (j : ℕ) = i + 1 → t * r j ≤ r i) → c₁ ≤ ∏ i, r i → ∏ i, r i ≤ c₂ → ∀ ρ : ℝ, 1 ≤ ρ → (∀ i j : Fin a, (j : ℕ) = i + 1 → r i ≤ ρ * r j) → ∑ i, (r i + (r i)⁻¹) ≤ C * ρ ^ K := by
  first | exact @GlobalTheory.RatioIneq.sum_add_inv_le_of_ratio_bounds | exact GlobalTheory.RatioIneq.sum_add_inv_le_of_ratio_bounds | (intros; apply GlobalTheory.RatioIneq.sum_add_inv_le_of_ratio_bounds <;> assumption)
end _root_.GlobalTheory.T
