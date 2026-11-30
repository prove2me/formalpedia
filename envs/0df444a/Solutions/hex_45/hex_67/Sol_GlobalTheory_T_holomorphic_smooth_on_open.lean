-- Prove2me | solution 1 for GlobalTheory.T.holomorphic_smooth_on_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:47:46.086598+00:00
-- url     : https://prove2.me/submissions/2f41ec6f-2ab3-4834-80c3-30c60c16574b

import Mathlib
import Definitions.hex_ec.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicSmoothOnOpen
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_b8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicSmoothOnOpenStatement
import Theorems.hex_73.hex_23.Thm_GlobalTheory_contDiffOn_real_of_differentiableOn_pt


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
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {s : Set (Pt E g)} {φ : Pt E g → ℂ}, IsOpen s → DifferentiableOn ℂ φ s → ContDiffOn ℝ ∞ φ s := by
  first | exact @GlobalTheory.contDiffOn_real_of_differentiableOn_pt | exact GlobalTheory.contDiffOn_real_of_differentiableOn_pt | (intros; apply GlobalTheory.contDiffOn_real_of_differentiableOn_pt <;> assumption)
end _root_.GlobalTheory.T
