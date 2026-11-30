-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.IsSchwartzBruhat.exists_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:29:11.377165+00:00
-- url     : https://prove2.me/submissions/d5783487-cfe7-43c7-8eca-d27556945135

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure Polynomial ValuativeRel
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
namespace GroundTheory.Automorphic.GodementJacquet
namespace IsSchwartzBruhat
theorem _root_.solution {Φ : Matrix (Fin m) (Fin m) F → ℂ} (hΦ : IsSchwartzBruhat Φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X, ‖Φ X‖ ≤ B := by
  obtain ⟨B, hB⟩ := hΦ.1.continuous.bounded_above_of_compact_support hΦ.2
  exact ⟨max B 0, le_max_right _ _, fun X => (hB X).trans (le_max_left _ _)⟩
end IsSchwartzBruhat
end GroundTheory.Automorphic.GodementJacquet
