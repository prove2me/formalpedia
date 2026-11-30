-- Prove2me | solution 1 for GlobalTheory.T.log_bound_descends_to_smaller_set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:38:40.717367+00:00
-- url     : https://prove2.me/submissions/1ed5947a-5188-4ece-a38c-fc8662b332a8

import Mathlib
import Definitions.hex_db.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBoundDescendsToSmallerSet
import Mathlib
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_64.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBoundDescendsToSmallerSetStatement
import Theorems.hex_66.hex_fe.Thm_GlobalTheory_poissonInt_update_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (e : ℕ) (S : Finset (Fin e)) (i : Fin e) (c : Fin e → ℂ) (R r : ℝ) (f : (Fin e → ℂ) → ℝ), 0 < r → r < R → c i = 0 → i ∉ S → ContinuousOn f {z | z ∈ Metric.ball c R ∧ ∀ k ∈ insert i S, z k ≠ 0} → (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ z ∈ Metric.ball c R, (∀ k ∈ insert i S, z k ≠ 0) → |f z| ≤ K - ε * ∑ k ∈ insert i S, Real.log ‖z k‖) → ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ z ∈ Metric.ball c r, (∀ k ∈ S, z k ≠ 0) → |ReciprocityTheory.AnForm.A.poissonInt (fun ζ => f (Function.update z i ζ)) r (z i)| ≤ K - ε * ∑ k ∈ S, Real.log ‖z k‖ := by
  first | exact @GlobalTheory.poissonInt_update_bound | exact GlobalTheory.poissonInt_update_bound | (intros; apply GlobalTheory.poissonInt_update_bound <;> assumption)
end _root_.GlobalTheory.T
