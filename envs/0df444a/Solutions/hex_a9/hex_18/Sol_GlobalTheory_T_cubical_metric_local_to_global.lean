-- Prove2me | solution 1 for GlobalTheory.T.cubical_metric_local_to_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:20:38.553665+00:00
-- url     : https://prove2.me/submissions/790f7b78-de38-4971-9edb-4636cf21c7af

import Mathlib
import Definitions.hex_be.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalMetricLocalToGlobal
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSectionStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_42.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalMetricLocalToGlobalStatement
import Theorems.hex_97.hex_63.Thm_GlobalTheory_cubicalMetric_exists_of_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (j : Fl g → Pt E g → ℂ) (r : E → ℂ), (∀ b₀ ∈ B, ∃ U : Set E, IsOpen U ∧ b₀ ∈ U ∧ U ⊆ B ∧ ∃ h, IsCubicalMetric U τ j r h) → ∃ h, IsCubicalMetric B τ j r h := by
  first | exact @GlobalTheory.cubicalMetric_exists_of_local | exact GlobalTheory.cubicalMetric_exists_of_local | (intros; apply GlobalTheory.cubicalMetric_exists_of_local <;> assumption)
end _root_.GlobalTheory.T
