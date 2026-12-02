-- Prove2me | solution 1 for BOLDSelect.Balance.pairwise_chernoff_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:21:18.673543+00:00
-- url     : https://prove2.me/submissions/a9315078-f089-4fd2-944d-0d910f69434d

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma ge4_lintegral_sum {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (s : Finset (Fin M × ℕ)) (c : Fin M × ℕ → ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ p ∈ s, c p * W p.1 p.2 ω)) ∂P =
      ∏ p ∈ s, ∫⁻ w, ENNReal.ofReal (Real.exp (c p * w)) ∂(F p.1) := by
  have hind : iIndepFun (fun p : Fin M × ℕ => fun ω =>
      ENNReal.ofReal (Real.exp (c p * W p.1 p.2 ω))) P :=
    hW.indep.comp (fun p w => ENNReal.ofReal (Real.exp (c p * w)))
      (fun p => by fun_prop)
  have hmeas : ∀ p : Fin M × ℕ, Measurable (fun ω =>
      ENNReal.ofReal (Real.exp (c p * W p.1 p.2 ω))) := fun p => by
    have := hW.meas p.1 p.2; fun_prop
  have h1 : ∀ ω, ENNReal.ofReal (Real.exp (∑ p ∈ s, c p * W p.1 p.2 ω)) =
      ∏ p ∈ s, ENNReal.ofReal (Real.exp (c p * W p.1 p.2 ω)) := by
    intro ω
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
  simp_rw [h1]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ hind hmeas]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← hW.law p.1 p.2, lintegral_map (by fun_prop) (hW.meas p.1 p.2)]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y) (m₁ m₂ : ℕ) (γ : ℝ) (hγ : 0 ≤ γ) :
    P {ω | (∑ k ∈ Finset.range m₁, W x k ω) / m₁ ≤ (∑ k ∈ Finset.range m₂, W y k ω) / m₂} ≤
        (∫⁻ w, ENNReal.ofReal (Real.exp (-γ / m₁ * w)) ∂(F x)) ^ m₁ *
          (∫⁻ w, ENNReal.ofReal (Real.exp (γ / m₂ * w)) ∂(F y)) ^ m₂ ∧
      ENNReal.log (P {ω | (∑ k ∈ Finset.range m₁, W x k ω) / m₁ ≤
          (∑ k ∈ Finset.range m₂, W y k ω) / m₂}) ≤
        (m₁ : EReal) * BellWilliams2001.ThresholdPolicy.logMGF (F x) id (-γ / m₁) +
          (m₂ : EReal) * BellWilliams2001.ThresholdPolicy.logMGF (F y) id (γ / m₂) := by
  set S := {ω | (∑ k ∈ Finset.range m₁, W x k ω) / m₁ ≤ (∑ k ∈ Finset.range m₂, W y k ω) / m₂}
    with hS
  set e₁ : ℕ ↪ Fin M × ℕ := Function.Embedding.sectR x ℕ with he₁
  set e₂ : ℕ ↪ Fin M × ℕ := Function.Embedding.sectR y ℕ with he₂
  set c : Fin M × ℕ → ℝ := fun p => if p.1 = x then -γ / m₁ else γ / m₂ with hc
  have hdisj : Disjoint ((Finset.range m₁).map e₁) ((Finset.range m₂).map e₂) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map, he₁, he₂, Function.Embedding.sectR_apply] at hp1 hp2
    obtain ⟨a, -, rfl⟩ := hp1
    obtain ⟨b, -, hb⟩ := hp2
    exact hxy (Prod.mk.inj hb).1.symm
  set g : Ω → ℝ := fun ω => γ * ((∑ k ∈ Finset.range m₂, W y k ω) / m₂ -
    (∑ k ∈ Finset.range m₁, W x k ω) / m₁) with hg
  have eg : ∀ ω, g ω =
      ∑ p ∈ (Finset.range m₁).map e₁ ∪ (Finset.range m₂).map e₂, c p * W p.1 p.2 ω := by
    intro ω
    rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    simp only [he₁, he₂, hc, hg, Function.Embedding.sectR_apply, if_true, if_neg hxy.symm]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hmom : ∫⁻ ω, ENNReal.ofReal (Real.exp (g ω)) ∂P =
      (∫⁻ w, ENNReal.ofReal (Real.exp (-γ / m₁ * w)) ∂(F x)) ^ m₁ *
        (∫⁻ w, ENNReal.ofReal (Real.exp (γ / m₂ * w)) ∂(F y)) ^ m₂ := by
    simp_rw [eg]
    rw [ge4_lintegral_sum P F W hW, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
    simp only [he₁, he₂, hc, Function.Embedding.sectR_apply, if_true, if_neg hxy.symm,
      Finset.prod_const, Finset.card_range]
  have hSm : MeasurableSet S := by
    have h1 : ∀ x k, Measurable (W x k) := hW.meas
    apply measurableSet_le <;> fun_prop
  have hmark : P S ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (g ω)) ∂P := by
    rw [← lintegral_indicator_one hSm]
    refine lintegral_mono fun ω => ?_
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω, Pi.one_apply, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.one_le_exp_iff]
      have : (∑ k ∈ Finset.range m₁, W x k ω) / m₁ ≤ (∑ k ∈ Finset.range m₂, W y k ω) / m₂ := hω
      simp only [hg]
      exact mul_nonneg hγ (by linarith)
    · rw [Set.indicator_of_notMem hω]; exact zero_le
  have hbound := hmark.trans hmom.le
  refine ⟨hbound, ?_⟩
  have := ENNReal.log_monotone hbound
  rw [ENNReal.log_mul_add, ENNReal.log_pow, ENNReal.log_pow] at this
  simpa [BellWilliams2001.ThresholdPolicy.logMGF] using this


