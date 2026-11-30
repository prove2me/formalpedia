-- Prove2me | solution 1 for GlobalTheory.T.metric_bundle_isomorphism_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:37:40.240143+00:00
-- url     : https://prove2.me/submissions/8a0047cf-aaa4-4ad9-b604-fb3e156f13a8

import Mathlib
import Definitions.hex_c1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricBundleIsomorphismFlat
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_e6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricBundleIsomorphismFlatStatement
import Theorems.hex_25.hex_38.Thm_GlobalTheory_BundleIsoMetric_div_normSq_isMetric_chernIsFlat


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
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (M : Submodule ℤ (Fl g)) (j j' : Fl g → Pt E g → ℂ) (h : Pt E g → ℝ) (φ : Pt E g → ℂ), IsMetric B τ M j h → ChernIsFlat B τ h → IsBundleIso B τ M j j' φ → IsMetric B τ M j' (fun P => h P / ‖φ P‖ ^ 2) ∧ ChernIsFlat B τ (fun P => h P / ‖φ P‖ ^ 2) := by
  first | exact @GlobalTheory.BundleIsoMetric.div_normSq_isMetric_chernIsFlat | exact GlobalTheory.BundleIsoMetric.div_normSq_isMetric_chernIsFlat | (intros; apply GlobalTheory.BundleIsoMetric.div_normSq_isMetric_chernIsFlat <;> assumption)
end _root_.GlobalTheory.T
