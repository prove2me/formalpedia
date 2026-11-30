-- Prove2me | solution 1 for GlobalTheory.T.positive_quadratic_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:58:50.789804+00:00
-- url     : https://prove2.me/submissions/13ea3782-4be2-43bb-85a9-64cc2b63748a

import Mathlib
import Definitions.hex_1d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveQuadraticLowerBound
import Mathlib
import Definitions.hex_df.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveQuadraticLowerBoundStatement
import Theorems.hex_68.hex_23.Thm_GlobalTheory_coercive_of_re_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℂ), (∀ x, x ≠ 0 → 0 < (Q x x).re) →
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ^ 2 ≤ (Q x x).re := by
  first | exact @GlobalTheory.coercive_of_re_pos | exact GlobalTheory.coercive_of_re_pos | (intros; apply GlobalTheory.coercive_of_re_pos <;> assumption)
end _root_.GlobalTheory.T
