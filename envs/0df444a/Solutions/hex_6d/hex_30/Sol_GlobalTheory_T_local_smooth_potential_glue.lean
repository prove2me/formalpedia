-- Prove2me | solution 1 for GlobalTheory.T.local_smooth_potential_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:07:33.840934+00:00
-- url     : https://prove2.me/submissions/8d8f7bd4-4c25-4855-9eda-b85e51477f02

import Mathlib
import Definitions.hex_6b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSmoothPotentialGlue
import Definitions.hex_9e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSmoothPotentialGlueStatement
import Theorems.hex_93.hex_7a.Thm_GlobalTheory_smooth_local_exp_glue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {e : ℕ} (N c : (Fin e → ℂ) → ℝ) (B : Set (Fin e → ℂ)), IsOpen B → Dense {z | c z ≠ 0} → (∀ z0 ∈ B, ∃ V : Set (Fin e → ℂ), IsOpen V ∧ z0 ∈ V ∧ ∃ F : (Fin e → ℂ) → ℝ, ContDiffOn ℝ ∞ F V ∧ ∀ z ∈ V ∩ B, N z = c z * Real.exp (-F z)) → ∃ f : (Fin e → ℂ) → ℝ, ContDiffOn ℝ ∞ f B ∧ ∀ z ∈ B, N z = c z * Real.exp (-f z) := by
  first | exact @GlobalTheory.smooth_local_exp_glue | exact GlobalTheory.smooth_local_exp_glue | (intros; apply GlobalTheory.smooth_local_exp_glue <;> assumption)
end _root_.GlobalTheory.T
