-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.IsCentralCoeff.exists_bound_tile
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:54:34.655485+00:00
-- url     : https://prove2.me/submissions/3742e1db-03cd-4940-869c-6b9431e6a4ba

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
import Theorems.hex_89.hex_88.Thm_GroundTheory_Automorphic_GodementJacquet_IsCentralCoeff_exists_compact_tile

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
open GroundTheory.Automorphic.GodementJacquet.IsCentralCoeff
variable {α : ℂ} {c : GL (Fin m) F → ℂ}
namespace GroundTheory.Automorphic.GodementJacquet.IsCentralCoeff
theorem _root_.solution [NeZero m] (hc : IsCentralCoeff m α c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g ∈ tile F m 0, ‖c g‖ ≤ B := by
  obtain ⟨K, hK, hKc⟩ := hc.exists_compact_tile
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuous.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun g hg => ?_⟩
  by_cases h : c g = 0
  · rw [h, norm_zero]; exact le_max_right _ _
  · exact (hB g (hKc g hg h)).trans (le_max_left _ _)
end GroundTheory.Automorphic.GodementJacquet.IsCentralCoeff
