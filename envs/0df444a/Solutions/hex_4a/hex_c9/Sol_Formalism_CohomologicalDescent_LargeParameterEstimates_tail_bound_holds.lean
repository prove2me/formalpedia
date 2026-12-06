-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LargeParameterEstimates.tail_bound_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:23:00.178378+00:00
-- url     : https://prove2.me/submissions/a1e64b56-b569-4038-bbda-9201d9afd109

import Definitions.hex_e1.hex_fc.Def_Formalism_PieriBlockIdeals_TailInequalityEventually
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_21.hex_bb.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkage
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
import Theorems.hex_65.hex_61.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_large_parameter_facts_of_hyp
import Theorems.hex_f1.hex_57.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_maximal_index_size_bound
import Theorems.hex_12.hex_2d.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_small_term_bound_first
import Theorems.hex_46.hex_1d.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_small_term_bound_second
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Finset
namespace Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds
private theorem pow_le_pow_add_of_one_le {A : ℝ} (hA : 1 ≤ A) (i k : ℕ) : A ^ i ≤ A ^ (i + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, pow_succ]
    nlinarith [mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ A) (i + k)) (sub_nonneg.2 hA)]
end Formalism.CohomologicalDescent.LargeParameterEstimates
end
end
section
noncomputable section
open Finset
namespace Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds
theorem small_term_bound_third : Small3 := by
  intro P X' A hH hR hB
  have F := large_parameter_facts_of_hyp hH hR hB
  have hb := F.b_pos
  have hX := F.X_pos
  have hA0 : 0 ≤ A := by linarith [F.A_ge]
  have hx0 : 0 ≤ P.x := by linarith [F.x_ge]
  have hL0 : 0 ≤ P.L := by linarith [F.L_ge]
  have hS0 : 0 ≤ P.S := by linarith [F.S1]
  have ht0 : (0 : ℝ) ≤ P.t := Nat.cast_nonneg _
  have hf0 : (0 : ℝ) ≤ P.f := Nat.cast_nonneg _
  have hNr0 : (0 : ℝ) ≤ P.Nr := Nat.cast_nonneg _
  have hkm0 : (0 : ℝ) ≤ P.kmax := Nat.cast_nonneg _
  have hη : (P.t : ℝ) ≤ P.η := F.tη
  have c1 : P.S + P.η ≤ P.b / X' := by
    rw [le_div_iff₀ hX]; linarith [hR.sum_le]
  have hB0 : 0 ≤ P.b / X' := div_nonneg hb.le hX.le
  have hK := (maximal_index_size_bound P X' A hH hR hB).2.2.2.2
  have hA4 : 1 ≤ A ^ 4 := by simpa using pow_le_pow_add_of_one_le F.A_ge 0 4
  have hx2 : 25 ≤ P.x ^ 2 := by nlinarith [F.x_ge]
  have hq : 25 ≤ A ^ 4 * P.x ^ 2 := by
    nlinarith [mul_le_mul hA4 hx2 (by norm_num) (by positivity)]
  have hq0 : 0 ≤ A ^ 4 * P.x ^ 2 := by positivity
  have hSB : P.S ≤ P.b / X' := by linarith
  have hL16 : 16 ≤ P.L ^ 2 := by nlinarith [mul_le_mul F.L_ge F.L_ge (by norm_num) hL0]
  have c2 : P.S + P.η + (P.t : ℝ) + 2 * (P.kmax : ℝ) + 6
      ≤ 5 * A ^ 4 * P.x ^ 2 * (P.L ^ 2 + P.b / X') := by
    nlinarith [mul_le_mul_of_nonneg_left hSB hq0,
      mul_nonneg (by linarith : (0 : ℝ) ≤ A ^ 4 * P.x ^ 2 - 1) hB0,
      mul_le_mul_of_nonneg_right hq (sq_nonneg P.L)]
  have hNrA : (P.Nr : ℝ) ≤ 2 * A := by linarith [F.Nr2, F.tA]
  have hNr2 : (P.Nr : ℝ) ^ 2 ≤ 4 * A ^ 2 := by
    nlinarith [mul_le_mul hNrA hNrA hNr0 (by linarith)]
  have hfN : (P.f : ℝ) * (P.Nr : ℝ) ^ 2 ≤ 4 * A ^ 3 := by
    nlinarith [mul_le_mul F.fA hNr2 (sq_nonneg _) hA0]
  have c3 : (P.f : ℝ) * (P.Nr : ℝ) ^ 2 * P.L ≤ 4 * A ^ 3 * P.L :=
    mul_le_mul_of_nonneg_right hfN hL0
  have c4 : (P.S + P.η + (P.t : ℝ) + 2 * (P.kmax : ℝ) + 6) * (P.f : ℝ) * (P.Nr : ℝ) ^ 2 * P.L ≤
      20 * A ^ 7 * P.x ^ 2 * P.L * (P.L ^ 2 + P.b / X') := by
    have hpos : 0 ≤ (P.f : ℝ) * (P.Nr : ℝ) ^ 2 * P.L :=
      mul_nonneg (mul_nonneg hf0 (sq_nonneg _)) hL0
    have hpos2 : 0 ≤ 5 * A ^ 4 * P.x ^ 2 * (P.L ^ 2 + P.b / X') :=
      mul_nonneg (by positivity) (by positivity)
    nlinarith [mul_le_mul c2 c3 hpos hpos2]
  have hbb : P.b = Real.exp P.L := rfl
  have hXB : X' * (P.b / X') = P.b := by field_simp
  have c5 : 20 * A ^ 7 * P.x ^ 2 * P.L * (P.L ^ 2 + P.b / X') ≤ P.b := by
    nlinarith [hB.b3, mul_le_mul_of_nonneg_right hB.X3 hB0]
  exact ⟨c1, c2, c3, c4, c5⟩
end Formalism.CohomologicalDescent.LargeParameterEstimates
end
end
section
noncomputable section
open Finset
namespace Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds
theorem sum_of_small_terms_bound : SmallSum := by
  intro P X' A T hH hR hB hT
  have F := large_parameter_facts_of_hyp hH hR hB
  have hb := F.b_pos
  obtain ⟨-, -, -, a4, a5⟩ := small_term_bound_first P X' A T hH hR hB hT
  obtain ⟨b1, b2, b3⟩ := small_term_bound_second P X' A hH hR hB
  obtain ⟨-, -, -, c4, c5⟩ := small_term_bound_third P X' A hH hR hB
  refine ⟨by linarith, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left F.m2 hb.le]
end Formalism.CohomologicalDescent.LargeParameterEstimates
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds
theorem solution : TailInequalitySum := by
  intro P X' A T hH hR hB hT
  have h := sum_of_small_terms_bound P X' A T hH hR hB hT
  unfold totalBound
  nlinarith [h.1, h.2]
