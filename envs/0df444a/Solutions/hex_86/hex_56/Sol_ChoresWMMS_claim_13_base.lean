-- Prove2me | solution 1 for ChoresWMMS.claim_13_base
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:54:34.149478+00:00
-- url     : https://prove2.me/submissions/073f9ce4-2c2b-47b5-bab4-1cc4fe3044e9

import Theorems.hex_52.hex_36.Thm_ChoresWMMS_lemma_2_budget

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ChoresWMMS
open Finset

namespace C13B

lemma cost1_B2 {k : ℕ} (x : T4Item k) (h : T4.inB 2 x = true) :
    T4.cost k 1 x = T4.weight k 2 + (if x = Sum.inl () then 1 - T4.weight k 2 else 0) := by
  rcases x with u | ⟨g, p | q⟩
  · simp [T4.cost]
  · simp only [T4.inB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have hg : g.val = 0 := by omega
    simp only [T4.cost, reduceCtorEq, if_false, add_zero]
    rw [if_neg (by omega), if_neg (by omega), hg]
  · simp only [T4.inB, decide_eq_true_eq] at h
    omega

lemma cost1_M22 {k : ℕ} (x : T4Item k) (h : T4.isM2 2 x = true) :
    T4.cost k 1 x = T4.weight k 2 / 2 := by
  rcases x with u | ⟨g, p | q⟩
  · simp [T4.isM2] at h
  · simp [T4.isM2] at h
  · simp only [T4.isM2, decide_eq_true_eq] at h
    simp only [T4.cost]
    rw [if_neg (by omega), if_neg (by omega), h]

lemma card_M22 {k : ℕ} (hk : 2 ≤ k) :
    (univ.filter (fun x : T4Item k => T4.isM2 2 x = true)).card = 2 ^ k := by
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [Fintype.sum_sum_type, T4.isM2]
  simp only [Finset.univ_unique, Finset.sum_singleton, Bool.false_eq_true, if_false,
    Finset.sum_const_zero, zero_add, decide_eq_true_eq]
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (k - 1))]
  · simp
  · intro g _ hg
    have : g.val ≠ 0 := fun h => hg (Fin.ext h)
    simpa using this
  · simp

end C13B

end ChoresWMMS

open ChoresWMMS ChoresWMMS.C13B Finset in
theorem solution (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 4 / ε ^ 2 < k) :
    (∑ x ∈ Finset.univ.filter (fun x : T4Item k => T4.inB 2 x = true), T4.cost k 1 x) =
        3 / 2 - 1 / (2 : ℝ) ^ k ∧
      (∑ x ∈ Finset.univ.filter (fun x : T4Item k => T4.isM2 2 x = true), T4.cost k 1 x) = 1 / 2 ∧
      ∀ β₁ : ℝ, β₁ = 1 → 2 - ε < (3 / 2 - 1 / (2 : ℝ) ^ k) + β₁ * (1 / 2) := by
  have he2 : ε ^ 2 < 1 := by nlinarith
  have h4 : (4 : ℝ) < 4 / ε ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hk5 : 5 ≤ k := by
    have : (4 : ℝ) < k := lt_trans h4 hk
    exact_mod_cast this
  have hw2 : T4.weight k 2 = 1 / (2 : ℝ) ^ k := by
    simp [T4.weight]
  obtain ⟨-, hcard, -, -⟩ := lemma_2_budget ε hε0 hε1 k hk 2 le_rfl (by omega)
  simp only [show 2 - 1 = 1 by rfl, pow_one] at hcard
  have hD : (2 : ℝ) ^ k ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_congr rfl (fun x hx => cost1_B2 x (Finset.mem_filter.mp hx).2),
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
    have hmem : (Sum.inl () : T4Item k) ∈ univ.filter (fun x : T4Item k => T4.inB 2 x = true) := by
      simp [T4.inB]
    rw [if_pos hmem, hcard, hw2]
    have hev : (2 ^ k / 2 : ℕ) * 2 = 2 ^ k := by
      have : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
      omega
    have hcast : ((2 ^ k / 2 : ℕ) : ℝ) = (2 : ℝ) ^ k / 2 := by
      rw [eq_div_iff (by norm_num)]; exact_mod_cast hev
    rw [hcast]
    field_simp
    ring
  · rw [Finset.sum_congr rfl (fun x hx => cost1_M22 x (Finset.mem_filter.mp hx).2),
      Finset.sum_const, nsmul_eq_mul, card_M22 (by omega), hw2]
    push_cast
    field_simp
  · intro β₁ hβ
    subst hβ
    have : 1 / (2 : ℝ) ^ k < ε := by
      have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk5
      have h2k : (k : ℝ) < (2 : ℝ) ^ k := by
        have := Nat.lt_two_pow_self (n := k)
        exact_mod_cast this
      have hεk : 1 / (k : ℝ) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at hk
        nlinarith
      calc 1 / (2 : ℝ) ^ k < 1 / (k : ℝ) :=
            one_div_lt_one_div_of_lt (by positivity) h2k
        _ < ε := hεk
    linarith
