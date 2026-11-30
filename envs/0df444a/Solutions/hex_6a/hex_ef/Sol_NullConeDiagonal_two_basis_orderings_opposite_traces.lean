-- Prove2me | solution 1 for NullConeDiagonal.two_basis_orderings_opposite_traces
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T00:57:02.078824+00:00
-- url     : https://prove2.me/submissions/dea93593-9dce-44e8-88eb-25b3536c74b1

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic

open Finset Filter
open scoped Topology

theorem solution (r : ℕ) (hr : 4 ≤ r) :
    let cut := fun (a b n : ℕ) => (range (a * n)).disjSum (range (b * n))
    let trace := fun (P : Finset (ℕ ⊕ ℕ)) =>
      ∑ i ∈ P, Sum.elim (fun _ => (1 : ℝ)) (fun _ => (-1 / 2 : ℝ)) i
    Monotone (cut 1 (r - 1)) ∧ Monotone (cut 2 1) ∧
      (∀ i, ∃ N, ∀ n ≥ N, i ∈ cut 1 (r - 1) n ∧ i ∈ cut 2 1 n) ∧
      (∀ n, trace (cut 1 (r - 1) n) = ((3 - (r : ℝ)) / 2) * n ∧
            trace (cut 2 1 n) = (3 / 2 : ℝ) * n) ∧
      Tendsto (fun n => trace (cut 1 (r - 1) n)) atTop atBot ∧
      Tendsto (fun n => trace (cut 2 1 n)) atTop atTop := by
  dsimp only
  have mono (a b : ℕ) : Monotone (fun n => (range (a * n)).disjSum (range (b * n))) := by
    intro m n h
    exact disjSum_mono (range_mono (Nat.mul_le_mul_left a h)) (range_mono (Nat.mul_le_mul_left b h))
  have traces (a b n : ℕ) :
      (∑ i ∈ (range (a*n)).disjSum (range (b*n)), Sum.elim (fun _ => (1 : ℝ))
        (fun _ => (-1 / 2 : ℝ)) i) = ((a : ℝ) - b / 2) * n := by
    simp [Finset.sum_disjSum, nsmul_eq_mul]
    <;> ring
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have rgt : (3 : ℝ) < r := by exact_mod_cast (show 3 < r by omega)
  have neg : (3 - (r : ℝ)) / 2 < 0 := by linarith
  refine ⟨mono _ _, mono _ _, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i with
    | inl i =>
      refine ⟨i + 1, ?_⟩
      intro n hn
      simp only [inl_mem_disjSum, mem_range, one_mul]
      omega
    | inr i =>
      refine ⟨i + 1, ?_⟩
      intro n hn
      have grows : n ≤ (r-1)*n := by
        simpa using Nat.mul_le_mul_right n (show 1 ≤ r-1 by omega)
      simp only [inr_mem_disjSum, mem_range, one_mul]
      omega
  · intro n
    rw [traces, traces, hcast]
    push_cast
    constructor <;> ring
  · simp_rw [traces, hcast]
    convert (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg neg using 1
    funext n
    push_cast
    ring
  · simp_rw [traces]
    convert (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0:ℝ) < 3/2) using 1
    funext n
    push_cast
    ring
