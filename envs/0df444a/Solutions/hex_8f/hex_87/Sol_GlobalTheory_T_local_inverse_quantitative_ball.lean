-- Prove2me | solution 1 for GlobalTheory.T.local_inverse_quantitative_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:37:40.326368+00:00
-- url     : https://prove2.me/submissions/81d588f2-e34d-406e-aada-cf3fc8f375cf

import Mathlib
import Definitions.hex_f3.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalInverseQuantitativeBall
import Mathlib
import Definitions.hex_f5.hex_ca.Def_ReciprocityTheory_L2DbarEstimates_IsLocalHomeomorph
import Definitions.hex_f4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalInverseQuantitativeBallStatement
import Theorems.hex_b5.hex_03.Thm_GlobalTheory_contDiffOn_one_injOn_ball_det_norm_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {d : ℕ} (U : Set (ReciprocityTheory.L2DbarEstimates.V d)) (v₀ : ReciprocityTheory.L2DbarEstimates.V d) (Ψ : ReciprocityTheory.L2DbarEstimates.V d → ReciprocityTheory.L2DbarEstimates.V d), IsOpen U → v₀ ∈ U → ContDiffOn ℝ 1 Ψ U → Function.Bijective (fderiv ℝ Ψ v₀) → ∃ r J L : ℝ, 0 < r ∧ 0 < J ∧ 0 ≤ L ∧ Metric.ball v₀ r ⊆ U ∧ Set.InjOn Ψ (Metric.ball v₀ r) ∧ ∀ v ∈ Metric.ball v₀ r, J ≤ |(fderiv ℝ Ψ v).det| ∧ ‖fderiv ℝ Ψ v‖ ≤ L := by
  first | exact @GlobalTheory.contDiffOn_one_injOn_ball_det_norm_bounds | exact GlobalTheory.contDiffOn_one_injOn_ball_det_norm_bounds | (intros; apply GlobalTheory.contDiffOn_one_injOn_ball_det_norm_bounds <;> assumption)
end _root_.GlobalTheory.T
