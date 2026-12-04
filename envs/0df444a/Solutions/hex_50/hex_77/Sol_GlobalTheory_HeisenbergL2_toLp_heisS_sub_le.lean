-- Prove2me | solution 1 for GlobalTheory.HeisenbergL2.toLp_heisS_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:58:40.341482+00:00
-- url     : https://prove2.me/submissions/52291204-5c9f-409c-aa75-0a916ab0a3df

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_6f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSeminormTranslateSubLineDerivLe
import Definitions.hex_fd.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSeminormLinearPhaseSecondOrderLe
import Definitions.hex_4c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSeminormSmulLeftLinearPhaseLe
import Definitions.hex_80.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergEquivariantIsometry
import Theorems.hex_67.hex_d4.Thm_GlobalTheory_HeisenbergL2_seminorm_heisS_sub_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.HeisenbergL2
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]
namespace GlobalTheory.HeisenbergL2
theorem _root_.solution (μ : Measure V) [μ.HasTemperateGrowth] (a : V) (L : V →L[ℝ] ℝ) (c : ℝ)
    (f : 𝓢(V, ℂ)) : ∃ K : ℝ, ∀ t : ℝ, |t| ≤ 1 →
      ‖(heisS a L c t f - f - (t : ℂ) • derS a L f).toLp 2 μ‖ ≤ K * t ^ 2 := by
  obtain ⟨k, C, hC0, hC⟩ := SchwartzMap.norm_toLp_le_seminorm ℂ ℂ 2 μ
  choose K hK using fun p : ℕ × ℕ => seminorm_heisS_sub_le a L c f p.1 p.2
  refine ⟨C * ∑ p ∈ Finset.Iic (k, 0), |K p|, fun t ht => ?_⟩
  refine (hC _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  rw [Finset.sum_mul]
  refine Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun _ _ => by positivity) fun p hp => ?_
  refine ((hK p t ht).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg t))).trans ?_
  exact Finset.single_le_sum (f := fun q => |K q| * t ^ 2) (fun _ _ => by positivity) hp
end GlobalTheory.HeisenbergL2
