-- Prove2me | solution 1 for GlobalTheory.T.holomorphic_log_on_convex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:22:35.259419+00:00
-- url     : https://prove2.me/submissions/bea156c9-cf65-4ae8-80b1-fd0c85bf97e4

import Mathlib
import Definitions.hex_e4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicLogOnConvex
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_66.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicLogOnConvexStatement
import Theorems.hex_ca.hex_0f.Thm_GlobalTheory_ConvexHolLog_exists_differentiableOn_log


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
theorem _root_.solution : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {S : Set F}, Convex ℝ S → IsOpen S → ∀ f : F → ℂ, DifferentiableOn ℂ f S → (∀ x ∈ S, f x ≠ 0) → ∃ L : F → ℂ, DifferentiableOn ℂ L S ∧ ∀ x ∈ S, f x = Complex.exp (L x) := by
  first | exact @GlobalTheory.ConvexHolLog.exists_differentiableOn_log | exact GlobalTheory.ConvexHolLog.exists_differentiableOn_log | (intros; apply GlobalTheory.ConvexHolLog.exists_differentiableOn_log <;> assumption)
end _root_.GlobalTheory.T
