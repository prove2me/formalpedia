-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LargeParameterEstimates.polynomial_inequality_large_x
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T07:14:10.721992+00:00
-- url     : https://prove2.me/submissions/06e9d8d3-50ed-453e-97cd-fc9f340f859b

import Definitions.hex_e1.hex_fc.Def_Formalism_PieriBlockIdeals_TailInequalityEventually
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_21.hex_bb.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkage
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
import Theorems.hex_2f.hex_bb.Thm_Formalism_CohomologicalDescent_Down_hL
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
theorem _root_.solution (A x L S t : ℝ) (hA : 1 ≤ A) (hx : 5 ≤ x) (hL : 4 ≤ L) (hS : 0 ≤ S)
    (ht : t ≤ A) :
    4 * A ^ 4 * x * L ^ 2 + 2 * A ^ 3 * (S + t + L) + t ≤ A ^ 4 * x ^ 2 * (L ^ 2 + S) := by
  have hA0 : 0 ≤ A := by linarith
  have hA3 : 1 ≤ A ^ 3 := by simpa using pow_le_pow_add_of_one_le hA 0 3
  have h34 : A ^ 3 ≤ A ^ 4 := pow_le_pow_add_of_one_le hA 3 1
  have hA4 : A ≤ A ^ 4 := by simpa using pow_le_pow_add_of_one_le hA 1 3
  have hat : A ^ 3 * t ≤ A ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left ht (by linarith : (0 : ℝ) ≤ A ^ 3)]
  have hL0 : 0 ≤ L := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hA40 : 0 ≤ A ^ 4 := by positivity
  have p1 : 0 ≤ A ^ 4 * L ^ 2 * (x * (x - 5)) :=
    mul_nonneg (by positivity) (mul_nonneg hx0 (by linarith))
  have hx25 : 0 ≤ x ^ 2 - 25 := by nlinarith
  have p2 : 0 ≤ S * (A ^ 4 * x ^ 2 - 2 * A ^ 3) := by
    apply mul_nonneg hS
    nlinarith [mul_nonneg (sub_nonneg.2 h34) (sq_nonneg x),
      mul_nonneg (by linarith : (0 : ℝ) ≤ A ^ 3) hx25]
  have hxL : 0 ≤ x * L - 20 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hL)]
  have p3 : 0 ≤ A ^ 4 * (L * (x * L - 20)) := mul_nonneg hA40 (mul_nonneg hL0 hxL)
  have p4 : 0 ≤ (A ^ 4 - A ^ 3) * L := mul_nonneg (by linarith) hL0
  have p5 : 0 ≤ A ^ 4 * (L - 4) := mul_nonneg hA40 (by linarith)
  nlinarith [p1, p2, p3, p4, p5, hat, hA4, ht]
end Formalism.CohomologicalDescent.LargeParameterEstimates
