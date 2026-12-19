-- Prove2me | solution 2 for Formalism.CohomologicalDescent.LargeParameterEstimates.twelve_k_t_mul_lt_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T07:13:33.044029+00:00
-- url     : https://prove2.me/submissions/9aaef61d-d7c4-4bcb-84bc-73b96392a505

import Definitions.hex_e1.hex_fc.Def_Formalism_PieriBlockIdeals_TailInequalityEventually
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_21.hex_bb.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkage
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
import Theorems.hex_65.hex_61.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_large_parameter_facts_of_hyp
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply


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

set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds
namespace Formalism.CohomologicalDescent.LargeParameterEstimates
theorem _root_.solution {P : Par} {X' A : ℝ} (hH : P.Hyp) (hR : Rows P X' A)
    (hB : Big P.L P.x X' A) : 12 * (P.k : ℝ) * (P.t : ℝ) * P.b' < P.b := by
  have F := large_parameter_facts_of_hyp hH hR hB
  have hb := F.b_pos
  have hX := F.X_pos
  have hA0 : 0 ≤ A := by linarith [F.A_ge]
  have hx0 : 0 < P.x := by linarith [F.x_ge]
  have hL0 : 0 ≤ P.L := by linarith [F.L_ge]
  have ht0 : (0 : ℝ) ≤ P.t := Nat.cast_nonneg _
  have hkt : (P.k : ℝ) * P.t ≤ A ^ 2 := by nlinarith [mul_le_mul F.kA F.tA ht0 hA0]
  have h27 : A ^ 2 ≤ A ^ 7 := pow_le_pow_add_of_one_le F.A_ge 2 5
  have hA2 : 1 ≤ A ^ 2 := by simpa using pow_le_pow_add_of_one_le F.A_ge 0 2
  have hxL : 20 ≤ P.x * P.L := by
    nlinarith [mul_le_mul F.x_ge F.L_ge (by norm_num) hx0.le]
  have key : 12 * (P.k : ℝ) * P.t * P.x < X' := by
    have p1 : (P.k : ℝ) * P.t * P.x ≤ A ^ 2 * P.x := mul_le_mul_of_nonneg_right hkt hx0.le
    have p2 : A ^ 2 * (P.x * (P.x * P.L)) ≤ A ^ 7 * (P.x * (P.x * P.L)) :=
      mul_le_mul_of_nonneg_right h27 (by positivity)
    have p3 : A ^ 2 * P.x * 20 ≤ A ^ 2 * P.x * (P.x * P.L) :=
      mul_le_mul_of_nonneg_left hxL (by positivity)
    have p4 : 0 < A ^ 2 * P.x := by positivity
    nlinarith [hB.X3]
  calc 12 * (P.k : ℝ) * P.t * P.b' = 12 * (P.k : ℝ) * P.t * P.x * P.b / X' := by
        rw [hR.b'_eq]; ring
    _ < P.b := by
        rw [div_lt_iff₀ hX]
        nlinarith [mul_lt_mul_of_pos_right key hb]
end Formalism.CohomologicalDescent.LargeParameterEstimates
