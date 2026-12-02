-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_polySublevel_zero_6776031a4306
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:32.762039+00:00
-- url     : https://prove2.me/submissions/43db3d9d-923e-45b9-bbff-c5416c750ec8

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsArea
import Definitions.hex_e4.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_IsAddHaarMeasureHausdorffMeasureEuclideanSpaceCo
import Definitions.hex_db.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPolySublevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory MvPolynomial
open scoped ENNReal
noncomputable section
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (Q : MvPolynomial (Fin 0) ℂ) (hQ : Q ≠ 0) (R : ℝ) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
      volume {x : Fin 0 → ℂ | x ∈ Metric.ball 0 R ∧ ‖eval x Q‖ ≤ η} ≤ ENNReal.ofReal (C * η ^ α) := by
  have hQc := eq_C_of_isEmpty Q
  have hc : Q.coeff 0 ≠ 0 := fun h => hQ (by rw [hQc, h, map_zero])
  have hc0 : 0 < ‖Q.coeff 0‖ := norm_pos_iff.2 hc
  refine ⟨‖Q.coeff 0‖⁻¹, 1, inv_pos.2 hc0, one_pos, fun η hη hη1 => ?_⟩
  by_cases hle : ‖Q.coeff 0‖ ≤ η
  · calc volume {x : Fin 0 → ℂ | x ∈ Metric.ball 0 R ∧ ‖eval x Q‖ ≤ η}
        ≤ volume (Set.univ : Set (Fin 0 → ℂ)) := measure_mono (Set.subset_univ _)
      _ = 1 := by simp [volume_pi]
      _ ≤ ENNReal.ofReal (‖Q.coeff 0‖⁻¹ * η ^ (1 : ℝ)) := by
        rw [Real.rpow_one, ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        rw [le_inv_mul_iff₀ hc0, mul_one]
        exact hle
  · have hempty : {x : Fin 0 → ℂ | x ∈ Metric.ball 0 R ∧ ‖eval x Q‖ ≤ η} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro _
      rw [hQc, eval_C]
      exact lt_of_not_ge hle
    rw [hempty, measure_empty]
    exact bot_le
end GroundTheory.Heights₂.Heights
