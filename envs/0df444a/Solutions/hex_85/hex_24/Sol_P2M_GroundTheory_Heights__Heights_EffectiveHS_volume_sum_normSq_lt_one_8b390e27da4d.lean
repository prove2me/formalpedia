-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_volume_sum_normSq_lt_one_8b390e27da4d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:46:31.251994+00:00
-- url     : https://prove2.me/submissions/5a8837a9-67d7-4fef-a95c-72b3050f335e

import Mathlib
import Definitions.hex_eb.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShellPolar
import Definitions.hex_fe.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShellPolar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set
noncomputable section
namespace GroundTheory.Heights₂.Heights.EffectiveHS
theorem _root_.solution (D : ℕ) :
    volume {w : Fin D → ℂ | ∑ i, ‖w i‖ ^ 2 < 1} =
      ENNReal.ofReal (Real.pi ^ D / (D.factorial : ℝ)) := by
  have h := Complex.volume_sum_rpow_lt_one (ι := Fin D) (p := 2) one_le_two
  simp only [Real.rpow_two] at h
  rw [h]
  congr 1
  have h2 : (2 : ℝ) / 2 + 1 = 2 := by norm_num
  have h3 : 2 * (Fintype.card (Fin D) : ℝ) / 2 + 1 = (D : ℝ) + 1 := by
    rw [Fintype.card_fin]; ring
  rw [h2, h3, Real.Gamma_two, Real.Gamma_nat_eq_factorial, mul_one, Fintype.card_fin]
end GroundTheory.Heights₂.Heights.EffectiveHS
