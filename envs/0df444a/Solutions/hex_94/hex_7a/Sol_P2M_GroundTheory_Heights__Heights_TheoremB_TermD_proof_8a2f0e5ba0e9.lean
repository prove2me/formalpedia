-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_TermD_proof_8a2f0e5ba0e9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:51.296862+00:00
-- url     : https://prove2.me/submissions/f07855dd-c712-4345-96e7-706a70ec8564

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_9d.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTermD
import Theorems.hex_dd.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_termD_term_le_a61887808f88

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open Finset Filter Topology
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace TermD
theorem _root_.solution : TermD.Statement := by
  intro C7 hC7
  refine ⟨2 + C7 / Real.log 2, ?_⟩
  intro d S B0 A0 hB0 h7 hA
  obtain ⟨hlow, -⟩ := h7 A0 hA
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB0r : (2 : ℝ) ≤ B0 := by exact_mod_cast hB0
  have hlogB : Real.log 2 ≤ Real.log B0 := Real.log_le_log (by norm_num) hB0r
  have hC7le : C7 ≤ C7 / Real.log 2 * Real.log B0 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hlogB hC7
  have hsum : ∑ p ∈ S.level.primeFactors.filter (fun p => B0 < p),
        (p : ℝ) * Real.log p / ((p : ℝ) ^ 2 - 1) ≤
      2 * ∑ p ∈ S.level.primeFactors, Real.log p / (p : ℝ) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ p ∈ S.level.primeFactors.filter (fun p => B0 < p), 2 * (Real.log p / p) :=
          Finset.sum_le_sum fun p hp =>
            termD_term_le (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).two_le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun p _ _ => mul_nonneg zero_le_two
            (div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)))
  have hS0 : 0 ≤ ∑ p ∈ S.level.primeFactors, Real.log p / (p : ℝ) :=
    Finset.sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hlogB0 : 0 ≤ Real.log B0 := le_trans hl2.le hlogB
  have hCpos : 0 ≤ C7 / Real.log 2 := div_nonneg hC7 hl2.le
  nlinarith [mul_nonneg hCpos hS0]
end TermD
end GroundTheory.Heights₂.Heights.TheoremB
