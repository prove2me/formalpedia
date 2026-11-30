-- Prove2me | solution 1 for GlobalTheory.T.levi_form_zero_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:29:31.493468+00:00
-- url     : https://prove2.me/submissions/54552766-f42d-4832-b9ab-e2724b3cf1fa

import Mathlib
import Definitions.hex_89.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormZeroExtension
import Mathlib
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormZeroExtensionStatement
import Theorems.hex_ba.hex_85.Thm_GlobalTheory_levi_eq_zero_of_eq_off_coord_hyperplane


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
theorem _root_.solution : ∀ (e : ℕ) (S : Finset (Fin e)) (i : Fin e) (c : Fin e → ℂ) (r : ℝ) (f g : (Fin e → ℂ) → ℝ), ContDiffOn ℝ ∞ g {z | z ∈ Metric.ball c r ∧ ∀ k ∈ S, z k ≠ 0} → (∀ z ∈ Metric.ball c r, (∀ k ∈ S, z k ≠ 0) → z i ≠ 0 → g z = f z) → (∀ z ∈ Metric.ball c r, (∀ k ∈ S, z k ≠ 0) → z i ≠ 0 → ∀ w, levi f z w = 0) → ∀ z ∈ Metric.ball c r, (∀ k ∈ S, z k ≠ 0) → ∀ w, levi g z w = 0 := by
  first | exact @GlobalTheory.levi_eq_zero_of_eq_off_coord_hyperplane | exact GlobalTheory.levi_eq_zero_of_eq_off_coord_hyperplane | (intros; apply GlobalTheory.levi_eq_zero_of_eq_off_coord_hyperplane <;> assumption)
end _root_.GlobalTheory.T
