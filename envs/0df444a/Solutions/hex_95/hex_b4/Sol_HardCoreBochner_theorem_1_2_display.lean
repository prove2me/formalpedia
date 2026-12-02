-- Prove2me | solution 1 for HardCoreBochner.theorem_1_2_display
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:24:21.030612+00:00
-- url     : https://prove2.me/submissions/da180234-6a74-43c8-8891-38be8f7a4cc9

import Definitions.hex_95.hex_27.Def_HardCoreBochner_Mmat
import Theorems.hex_4a.hex_18.Thm_HardCoreBochner_lemma_2_1
import Theorems.hex_4f.hex_75.Thm_HardCoreBochner_lemma_2_3

section
namespace HardCoreBochner

open scoped BigOperators
open Matrix

theorem chk_theorem_1_2_display {V : Type*} [Fintype V] [DecidableEq V] (μ : (V → Bool) → ℝ)
    (hμ : IsDownClosedLaw μ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM : ∀ σ, 0 < μ σ → ∀ x : V → ℝ, 0 ≤ x ⬝ᵥ (Mmat μ δ σ *ᵥ x)) (f : (V → Bool) → ℝ) :
    expect μ (fun σ => (fun v => Dplus v f σ) ⬝ᵥ (Mmat μ δ σ *ᵥ fun v => Dplus v f σ)) ≤
        ip μ (gen μ f) (gen μ f) + δ * ip μ f (gen μ f) ∧
      0 ≤ ip μ (gen μ f) (gen μ f) + δ * ip μ f (gen μ f) := by
  have h23 := lemma_2_3 μ hμ f
  have h21 := (lemma_2_1 μ hμ f f).1
  -- quadratic form expansion
  have hq : ∀ σ, (fun v => Dplus v f σ) ⬝ᵥ (Mmat μ δ σ *ᵥ fun v => Dplus v f σ) =
      (1 - δ) * ∑ v, rate μ v σ * Dplus v f σ * Dplus v f σ
        - ∑ u, ∑ v, rate μ v σ * (rate μ u (Function.update σ v true) - rate μ u σ) * Dplus v f σ * Dplus u f σ := by
    intro σ
    simp only [dotProduct, Matrix.mulVec, Mmat]
    simp only [Finset.mul_sum, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring_nf
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hes : ∀ g : V → (V → Bool) → ℝ, ∑ v, expect μ (g v) = expect μ (fun σ => ∑ v, g v σ) := by
    intro g; unfold expect; rw [Finset.sum_comm]; simp [Finset.mul_sum]
  have hE : expect μ (fun σ => (fun v => Dplus v f σ) ⬝ᵥ (Mmat μ δ σ *ᵥ fun v => Dplus v f σ)) =
      (1 - δ) * (∑ v, expect μ (fun σ => rate μ v σ * Dplus v f σ * Dplus v f σ)) -
      expect μ (fun σ => ∑ u, ∑ v, rate μ v σ *
          (rate μ u (Function.update σ v true) - rate μ u σ) * Dplus v f σ * Dplus u f σ) := by
    rw [hes]
    unfold expect
    simp only [hq, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro σ _; apply Finset.sum_congr rfl; intro v _; ring
  have hge : 0 ≤ expect μ (fun σ => (fun v => Dplus v f σ) ⬝ᵥ (Mmat μ δ σ *ᵥ fun v => Dplus v f σ)) := by
    unfold expect
    apply Finset.sum_nonneg; intro σ _
    by_cases hp : 0 < μ σ
    · exact mul_nonneg hp.le (hM σ hp _)
    · have : μ σ = 0 := le_antisymm (not_lt.mp hp) (hμ.nonneg _)
      simp [this]
  have hle : expect μ (fun σ => (fun v => Dplus v f σ) ⬝ᵥ (Mmat μ δ σ *ᵥ fun v => Dplus v f σ)) ≤
        ip μ (gen μ f) (gen μ f) + δ * ip μ f (gen μ f) := by
    rw [hE, ← h21]
    nlinarith [h23]
  exact ⟨hle, le_trans hge hle⟩

end HardCoreBochner
end

theorem solution : type_of% @HardCoreBochner.chk_theorem_1_2_display := @HardCoreBochner.chk_theorem_1_2_display
