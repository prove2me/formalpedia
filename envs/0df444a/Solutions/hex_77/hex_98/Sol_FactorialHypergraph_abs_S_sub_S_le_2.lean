-- Prove2me | solution 2 for FactorialHypergraph.abs_S_sub_S_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:34:58.879108+00:00
-- url     : https://prove2.me/submissions/5b94ef4f-6f99-4b7e-a018-711447588d44

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    |S N - S M| ≤ 2 / (M + 1) := by
  have key : ∀ N : ℕ, chi5 N + chi5 (N+1) + chi5 (N+2) + chi5 (N+3) + chi5 (N+4) = 0 := by
    intro N
    have h := Nat.mod_lt N (by norm_num : 5 > 0)
    unfold chi5
    rw [Nat.add_mod N 1, Nat.add_mod N 2, Nat.add_mod N 3, Nat.add_mod N 4]
    interval_cases (N % 5) <;> norm_num
  have bound : ∀ N : ℕ, |∑ n ∈ Finset.range N, chi5 n| ≤ 1 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      by_cases hN : N < 5
      · interval_cases N <;> norm_num [Finset.sum_range_succ, chi5]
      · obtain ⟨m, rfl⟩ : ∃ m, N = m + 5 := ⟨N - 5, by omega⟩
        have e : ∑ n ∈ Finset.range (m + 5), chi5 n = ∑ n ∈ Finset.range m, chi5 n := by
          simp only [Finset.sum_range_succ]
          have := key m
          rw [show m + 1 + 1 = m + 2 by ring, show m + 2 + 1 = m + 3 by ring, show m + 3 + 1 = m + 4 by ring] at *
          linarith
        rw [e]; exact ih m (by omega)
  set f : ℕ → ℝ := fun n => 1 / (n : ℝ) with hf
  set G : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, chi5 i with hG
  have hGb : ∀ k, |G k| ≤ 1 := fun k => bound k
  have hsplit : S N - S M = ∑ n ∈ Finset.Ioc M N, f n • chi5 n := by
    unfold S
    have e1 : ∀ K, Finset.Icc 1 K = Finset.Ioc 0 K := by
      intro K; ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [e1, e1, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le M) hMN]
    simp only [hf, smul_eq_mul]
    ring_nf
    apply Finset.sum_congr rfl; intro x _; ring
  rw [hsplit]
  rcases eq_or_lt_of_le hMN with h | hlt
  · subst h; simp; positivity
  rw [Finset.sum_Ioc_by_parts f chi5 hlt]
  have hfpos : ∀ n, 0 ≤ f n := fun n => by simp only [hf]; positivity
  have hdec : ∀ i, 1 ≤ i → f (i + 1) ≤ f i := by
    intro i hi
    simp only [hf]
    have : (1:ℝ) ≤ i := by exact_mod_cast hi
    apply one_div_le_one_div_of_le (by linarith); push_cast; linarith
  have htel : ∀ K, ∑ i ∈ Finset.Ioc M (M + K), (f i - f (i + 1)) = f (M + 1) - f (M + K + 1) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show M + (K + 1) = (M + K) + 1 by ring, Finset.sum_Ioc_succ_top (by omega), ih]
      ring
  have hsum : |∑ i ∈ Finset.Ioc M (N - 1), (f (i + 1) - f i) • G (i + 1)|
      ≤ f (M + 1) - f N := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∀ i ∈ Finset.Ioc M (N - 1), |(f (i + 1) - f i) • G (i + 1)| ≤ f i - f (i + 1) := by
      intro i hi
      have hi1 : 1 ≤ i := by simp only [Finset.mem_Ioc] at hi; omega
      rw [smul_eq_mul, abs_mul, abs_sub_comm, abs_of_nonneg (by linarith [hdec i hi1])]
      exact mul_le_of_le_one_right (by linarith [hdec i hi1]) (hGb _)
    refine (Finset.sum_le_sum hle).trans (le_of_eq ?_)
    obtain ⟨K, hK⟩ : ∃ K, N - 1 = M + K := ⟨N - 1 - M, by omega⟩
    rw [hK, htel K, show M + K + 1 = N by omega]
  have h1 : |f N • G (N + 1)| ≤ f N := by
    rw [smul_eq_mul, abs_mul, abs_of_nonneg (hfpos N)]
    exact mul_le_of_le_one_right (hfpos N) (hGb _)
  have h2 : |f (M + 1) • G (M + 1)| ≤ f (M + 1) := by
    rw [smul_eq_mul, abs_mul, abs_of_nonneg (hfpos _)]
    exact mul_le_of_le_one_right (hfpos _) (hGb _)
  have hfin : f (M + 1) = 1 / ((M : ℝ) + 1) := by simp only [hf]; push_cast; ring
  calc |f N • G (N + 1) - f (M + 1) • G (M + 1) - ∑ i ∈ Finset.Ioc M (N - 1), (f (i + 1) - f i) • G (i + 1)|
      ≤ |f N • G (N + 1)| + |f (M + 1) • G (M + 1)| + |∑ i ∈ Finset.Ioc M (N - 1), (f (i + 1) - f i) • G (i + 1)| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ f N + f (M + 1) + (f (M + 1) - f N) := by gcongr
    _ = 2 / ((M : ℝ) + 1) := by rw [hfin]; ring

