-- Prove2me | solution 1 for KendallQueues.GIMs.invariance_zero_of_row_sums
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:49.219526+00:00
-- url     : https://prove2.me/submissions/9b5af41d-939f-4461-aea8-c25547311f05

import Mathlib
import Definitions.hex_4c.hex_12.Def_QueueingFundamentals_Foundations_MarkovChain
import Definitions.hex_e4.hex_f3.Def_QueueingFundamentals_GM1_EmbeddedChain
import Definitions.hex_b1.hex_a1.Def_QueueingFundamentals_GM1_WaitingTime
import Definitions.hex_73.hex_f6.Def_KendallQueues_GIMs_Model

open QueueingFundamentals.Foundations

theorem solution (P : TransitionMatrix) (x : ℕ → ℝ)
    (habs : Summable (fun i => |x i|))
    (heq : ∀ j, j ≠ 0 → HasSum (fun α => x α * P.p α j) (x j)) :
    HasSum (fun α => x α * P.p α 0) (x 0) := by
  have row (i : ℕ) (a : ℝ) : HasSum (fun j => a * P.p i j) a := by
    simpa only [mul_one] using (P.row_sum i).mul_left a
  let f : ℕ → ℕ → ℝ := fun i j => x i * P.p i j
  have hpair : Summable (Function.uncurry f) := by
    have h : Summable (fun ij : ℕ × ℕ => |x ij.1| * P.p ij.1 ij.2) := by
      refine (summable_prod_of_nonneg (fun ij => mul_nonneg (abs_nonneg _) (P.nonneg _ _))).2
        ⟨fun i => (row i |x i|).summable, ?_⟩
      exact habs.congr fun i => (row i |x i|).tsum_eq.symm
    apply Summable.of_abs
    refine h.congr fun ij => ?_
    change _ = |x ij.1 * P.p ij.1 ij.2|
    rw [abs_mul, abs_of_nonneg (P.nonneg _ _)]
  have hcols : Summable (fun j => ∑' i, f i j) := hpair.prod_symm.prod
  have htotal : (∑' j, ∑' i, f i j) = ∑' i, x i :=
    hpair.tsum_comm.trans (tsum_congr fun i => (row i (x i)).tsum_eq)
  have htail : (∑' j, ∑' i, f i (j + 1)) = ∑' j, x (j + 1) :=
    tsum_congr fun j => (heq _ (Nat.succ_ne_zero j)).tsum_eq
  rw [hcols.tsum_eq_zero_add, habs.of_abs.tsum_eq_zero_add, htail] at htotal
  exact (hpair.prod_symm.prod_factor 0).hasSum_iff.mpr (add_right_cancel htotal)
