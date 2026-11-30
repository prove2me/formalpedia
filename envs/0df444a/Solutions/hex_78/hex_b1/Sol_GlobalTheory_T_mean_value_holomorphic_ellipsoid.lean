-- Prove2me | solution 1 for GlobalTheory.T.mean_value_holomorphic_ellipsoid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:44:04.864635+00:00
-- url     : https://prove2.me/submissions/3e044c89-6ace-42df-b822-ba6d242504fc

import Mathlib
import Definitions.hex_80.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValueHolomorphicEllipsoid
import Mathlib
import Definitions.hex_2e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValueHolomorphicEllipsoidStatement
import Theorems.hex_1a.hex_af.Thm_GlobalTheory_SubMeanBall_sub_mean_value_ball


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) (Hm : Matrix (Fin g) (Fin g) ℂ) (φ : (Fin g → ℂ) → ℂ) (r : ℝ), Hm.PosDef → Differentiable ℂ φ → 0 < r → ENNReal.ofReal (‖φ 0‖ ^ 2) * volume {w : Fin g → ℂ | (w ⬝ᵥ Hm.mulVec (star w)).re < r ^ 2} ≤ ∫⁻ w in {w : Fin g → ℂ | (w ⬝ᵥ Hm.mulVec (star w)).re < r ^ 2}, ENNReal.ofReal (‖φ w‖ ^ 2) := by
  first | exact @GlobalTheory.SubMeanBall.sub_mean_value_ball | exact GlobalTheory.SubMeanBall.sub_mean_value_ball | (intros; apply GlobalTheory.SubMeanBall.sub_mean_value_ball <;> assumption)
end _root_.GlobalTheory.T
