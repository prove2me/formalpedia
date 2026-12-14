-- Prove2me | solution 1 for SampMinEnt.lemma_6_15
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:05.211952+00:00
-- url     : https://prove2.me/submissions/c54580f1-8ef1-4732-ae60-6a4631ac4be6

import Mathlib
import Definitions.hex_1a.hex_59.Def_SampMinEnt_Samplers

open SampMinEnt

theorem solution (n r : ℕ) (ξ ε : ℝ) (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε)
    (P : Finset (Fin n) → ℝ) (hP : IsSampler n r ξ ε P) :
    IsParallelSampler n r ξ (Real.sqrt ε) (Real.sqrt ε) P := by
  classical
  intro M
  refine ⟨hP.1, ?_⟩
  intro ω hω β hβ
  let Z := fun s => ∑ a ∈ badSet β s ξ, ω a
  change prob P (fun s => Real.sqrt ε ≤ Z s) ≤ Real.sqrt ε
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hε)
  calc
    prob P (fun s => Real.sqrt ε ≤ Z s) * Real.sqrt ε
        ≤ ∑ s, P s * Z s := by
          unfold prob
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro s _
          split
          · exact mul_le_mul_of_nonneg_left ‹Real.sqrt ε ≤ Z s› (hP.1.1.1 s)
          · rw [zero_mul]
            exact mul_nonneg (hP.1.1.1 s) (Finset.sum_nonneg fun a _ => hω.1 a)
    _ = ∑ a, prob P (fun s => subsetAvg (β a) s ≤ fullAvg (β a) - ξ) * ω a := by
          simp only [Z, badSet, Finset.sum_filter, Finset.mul_sum, prob, Finset.sum_mul,
            mul_ite, ite_mul, mul_zero, zero_mul]
          rw [Finset.sum_comm]
    _ ≤ ∑ a, ε * ω a :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hP.2 (β a) (hβ a)) (hω.1 a)
    _ = Real.sqrt ε * Real.sqrt ε := by
          rw [← Finset.mul_sum, hω.2, mul_one, Real.mul_self_sqrt hε.le]
