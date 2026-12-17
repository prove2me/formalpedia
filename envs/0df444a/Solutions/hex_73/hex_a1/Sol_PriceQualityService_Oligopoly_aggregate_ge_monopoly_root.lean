-- Prove2me | solution 1 for PriceQualityService.Oligopoly.aggregate_ge_monopoly_root
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-06T11:16:46.344632+00:00
-- url     : https://prove2.me/submissions/008c3693-6f34-4310-a2e7-27ed049c31cf

import Mathlib
import Definitions.hex_b8.hex_b7.Def_PriceQualityService_Oligopoly_PriceRoot
import Theorems.hex_5a.hex_05.Thm_PriceQualityService_Oligopoly_priceRoot_le_add

open PriceQualityService.Oligopoly in
theorem solution {N : ℕ} (α a b c s q t : Fin N → ℝ) :
    (∃! m : ℝ, m = 1 + ∑ i, Real.exp (α i * q i - c i * q i ^ 2 - t i * (a i - b i * q i - s i) - m)) ∧
      ∀ A m : ℝ, 0 < A → IsAggregateRoot α a b c s q t A →
        m = 1 + ∑ i, Real.exp (α i * q i - c i * q i ^ 2 - t i * (a i - b i * q i - s i) - m) →
        m ≤ A := by
  set C : Fin N → ℝ := fun i => α i * q i - c i * q i ^ 2 - t i * (a i - b i * q i - s i) with hC
  have hCdef : ∀ i m, α i * q i - c i * q i ^ 2 - t i * (a i - b i * q i - s i) - m = C i - m :=
    fun i m => rfl
  simp only [hCdef]
  have hmono : ∀ x y : ℝ, x ≤ y → ∑ i, Real.exp (C i - y) ≤ ∑ i, Real.exp (C i - x) :=
    fun x y hxy => Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr (by linarith)
  have hnn : ∀ x : ℝ, 0 ≤ ∑ i, Real.exp (C i - x) :=
    fun x => Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
  refine ⟨?_, ?_⟩
  · -- existence and uniqueness of the fixed point
    set F : ℝ → ℝ := fun m => 1 + ∑ i, Real.exp (C i - m) - m with hF
    set m1 := 1 + ∑ i, Real.exp (C i - 1)
    have h1 : (1 : ℝ) ≤ m1 := by have := hnn 1; linarith
    have hF1 : 0 ≤ F 1 := by simp only [hF]; have := hnn 1; linarith
    have hFm1 : F m1 ≤ 0 := by
      simp only [hF]; have := hmono 1 m1 h1; linarith
    have hcont : ContinuousOn F (Set.Icc 1 m1) := by
      apply Continuous.continuousOn; rw [hF]; fun_prop
    obtain ⟨m, -, hFm⟩ := intermediate_value_Icc' h1 hcont ⟨hFm1, hF1⟩
    refine ⟨m, by simp only [hF] at hFm; linarith, ?_⟩
    intro m' hm'
    have hmeq : m = 1 + ∑ i, Real.exp (C i - m) := by simp only [hF] at hFm; linarith
    rcases le_total m m' with h | h
    · have := hmono m m' h; linarith
    · have := hmono m' m h; linarith
  · intro A m hA hagg hm
    have hsum : 1 + ∑ j, Real.exp (baseUtility α s q t j -
        priceRoot (unitCost a b c q t j) (baseUtility α s q t j) A) = A := by
      have h := hagg
      unfold IsAggregateRoot at h
      rw [← Finset.sum_div, ← add_div, div_eq_one_iff_eq hA.ne'] at h
      exact h
    by_contra H
    push_neg at H
    have hterm : ∀ j, Real.exp (C j - m) ≤ Real.exp (baseUtility α s q t j -
        priceRoot (unitCost a b c q t j) (baseUtility α s q t j) A) := by
      intro j
      have hej : Real.exp (baseUtility α s q t j -
          priceRoot (unitCost a b c q t j) (baseUtility α s q t j) A) ≤
          ∑ l, Real.exp (baseUtility α s q t l -
            priceRoot (unitCost a b c q t l) (baseUtility α s q t l) A) :=
        Finset.single_le_sum (f := fun l => Real.exp (baseUtility α s q t l -
            priceRoot (unitCost a b c q t l) (baseUtility α s q t l) A))
          (fun l _ => (Real.exp_pos _).le) (Finset.mem_univ j)
      have hle := priceRoot_le_add (unitCost a b c q t j) (baseUtility α s q t j) A
        (by linarith)
      apply Real.exp_le_exp.mpr
      have : C j = baseUtility α s q t j - unitCost a b c q t j := by
        simp only [hC, baseUtility, unitCost]; ring
      rw [this]
      linarith
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
    linarith
