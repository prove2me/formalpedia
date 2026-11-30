-- Prove2me | solution 1 for GlobalTheory.NilpExpLog.exp_truncLog_one_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:04:50.248696+00:00
-- url     : https://prove2.me/submissions/9d7d0c62-7bd8-40d9-b34f-4bc4f5f22f93

import Mathlib
import Definitions.hex_77.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpLogSeries
import Theorems.hex_dc.hex_a5.Thm_GlobalTheory_NilpExpLog_X_dvd_logPoly
import Theorems.hex_2c.hex_a1.Thm_GlobalTheory_NilpExpLog_X_pow_dvd_expPoly_comp_logPoly_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Finset
open GlobalTheory GlobalTheory.NilpExpLog
namespace GlobalTheory.NilpExpLog
theorem _root_.solution : ∀ (A : Type) [Ring A] [Algebra ℚ A] (D : ℕ) (n : A), n ^ D = 0 →
    IsNilpotent.exp (∑ j ∈ Finset.range D, ((-1 : ℚ) ^ j / ((j : ℚ) + 1)) • n ^ (j + 1)) = 1 + n := by
  intro A _ _ D n h
  rcases D with _ | N
  · have : Subsingleton A := subsingleton_of_zero_eq_one (by simpa using h.symm)
    exact Subsingleton.elim _ _
  have hvan : ∀ f : ℚ[X], X ^ (N + 1) ∣ f → aeval n f = 0 := by
    rintro f ⟨g, rfl⟩
    rw [map_mul, map_pow, aeval_X, h, zero_mul]
  have hS : aeval n (logPoly (N + 1)) =
      ∑ j ∈ Finset.range (N + 1), ((-1 : ℚ) ^ j / ((j : ℚ) + 1)) • n ^ (j + 1) := by
    rw [logPoly, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]
  have hpow : (aeval n (logPoly (N + 1))) ^ (N + 1) = 0 := by
    rw [← map_pow]; exact hvan _ (pow_dvd_pow_of_dvd (X_dvd_logPoly _) _)
  rw [← hS, IsNilpotent.exp_eq_sum hpow]
  have hE : aeval n ((expPoly (N + 1)).comp (logPoly (N + 1))) =
      ∑ i ∈ range (N + 1), ((i.factorial : ℚ))⁻¹ • (aeval n (logPoly (N + 1))) ^ i := by
    rw [aeval_comp, expPoly, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]
  rw [← hE]
  have h3 := hvan _ (X_pow_dvd_expPoly_comp_logPoly_sub N)
  rw [map_sub, sub_eq_zero] at h3
  rw [h3, map_add, map_one, aeval_X]
end GlobalTheory.NilpExpLog
