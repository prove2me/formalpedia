-- Prove2me | solution 1 for GlobalTheory.T.cubical_metric_of_flat_metric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:57:18.284365+00:00
-- url     : https://prove2.me/submissions/4f67e282-d3e1-4af5-bfea-0919f16505d2

import Mathlib
import Definitions.hex_0a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalMetricOfFlatMetric
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSectionStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_6d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalMetricOfFlatMetricStatement
import Theorems.hex_7d.hex_81.Thm_GlobalTheory_NormCubical_normalise_cubical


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
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (j : Fl g → Pt E g → ℂ) (h : Pt E g → ℝ) (r : E → ℂ), IsMetric B τ (stdLat g) j h → ChernIsFlat B τ h → IsRigidification B r → IsCubicalMetric B τ j r (fun P => h P / (h (zeroSec g P.1) * ‖r P.1‖ ^ 2)) := by
  first | exact @GlobalTheory.NormCubical.normalise_cubical | exact GlobalTheory.NormCubical.normalise_cubical | (intros; apply GlobalTheory.NormCubical.normalise_cubical <;> assumption)
end _root_.GlobalTheory.T
