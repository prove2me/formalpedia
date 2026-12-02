-- Prove2me | solution 1 for BOLDSelect.Balance.pairwise_logMGF_factorization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:09:59.842355+00:00
-- url     : https://prove2.me/submissions/fb6aa71e-8d01-468e-bd32-03e69e722d84

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

/-- Exponential moment of a finite linear combination of independent observations. -/
lemma ge1_lintegral_sum {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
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

lemma ge1_single {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x : Fin M) (m : ℕ) (γ : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * ((∑ k ∈ Finset.range m, W x k ω) / m))) ∂P =
      (∫⁻ w, ENNReal.ofReal (Real.exp (γ / m * w)) ∂(F x)) ^ m := by
  have e : ∀ ω, γ * ((∑ k ∈ Finset.range m, W x k ω) / m) =
      ∑ p ∈ (Finset.range m).map (Function.Embedding.sectR x ℕ),
        (γ / m) * W p.1 p.2 ω := by
    intro ω
    rw [Finset.sum_map, ← Finset.mul_sum]
    simp only [Function.Embedding.sectR_apply]
    ring
  simp_rw [e]
  rw [ge1_lintegral_sum P F W hW, Finset.prod_map]
  simp only [Function.Embedding.sectR_apply, Finset.prod_const, Finset.card_range]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y) (m₁ m₂ : ℕ) (γ₁ γ₂ : ℝ) :
    BellWilliams2001.ThresholdPolicy.logMGF P
        (fun ω => γ₁ * ((∑ k ∈ Finset.range m₁, W x k ω) / m₁) +
          γ₂ * ((∑ k ∈ Finset.range m₂, W y k ω) / m₂)) 1 =
      BellWilliams2001.ThresholdPolicy.logMGF P
          (fun ω => (∑ k ∈ Finset.range m₁, W x k ω) / m₁) γ₁ +
        BellWilliams2001.ThresholdPolicy.logMGF P
          (fun ω => (∑ k ∈ Finset.range m₂, W y k ω) / m₂) γ₂ ∧
    BellWilliams2001.ThresholdPolicy.logMGF P
        (fun ω => (∑ k ∈ Finset.range m₁, W x k ω) / m₁) γ₁ =
      (m₁ : EReal) * BellWilliams2001.ThresholdPolicy.logMGF (F x) id (γ₁ / m₁) ∧
    BellWilliams2001.ThresholdPolicy.logMGF P
        (fun ω => (∑ k ∈ Finset.range m₂, W y k ω) / m₂) γ₂ =
      (m₂ : EReal) * BellWilliams2001.ThresholdPolicy.logMGF (F y) id (γ₂ / m₂) := by
  unfold BellWilliams2001.ThresholdPolicy.logMGF
  set A := ∫⁻ w, ENNReal.ofReal (Real.exp (γ₁ / m₁ * w)) ∂(F x) with hA
  set B := ∫⁻ w, ENNReal.ofReal (Real.exp (γ₂ / m₂ * w)) ∂(F y) with hB
  have hs1 := ge1_single P F W hW x m₁ γ₁
  have hs2 := ge1_single P F W hW y m₂ γ₂
  -- the joint exponential moment
  set e₁ : ℕ ↪ Fin M × ℕ := Function.Embedding.sectR x ℕ with he₁
  set e₂ : ℕ ↪ Fin M × ℕ := Function.Embedding.sectR y ℕ with he₂
  set c : Fin M × ℕ → ℝ := fun p => if p.1 = x then γ₁ / m₁ else γ₂ / m₂ with hc
  have hdisj : Disjoint ((Finset.range m₁).map e₁) ((Finset.range m₂).map e₂) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map, he₁, he₂, Function.Embedding.sectR_apply] at hp1 hp2
    obtain ⟨a, -, rfl⟩ := hp1
    obtain ⟨b, -, hb⟩ := hp2
    exact hxy (Prod.mk.inj hb).1.symm
  have ejoint : ∀ ω, 1 * (γ₁ * ((∑ k ∈ Finset.range m₁, W x k ω) / m₁) +
      γ₂ * ((∑ k ∈ Finset.range m₂, W y k ω) / m₂)) =
      ∑ p ∈ (Finset.range m₁).map e₁ ∪ (Finset.range m₂).map e₂, c p * W p.1 p.2 ω := by
    intro ω
    rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    simp only [he₁, he₂, hc, Function.Embedding.sectR_apply, if_true, if_neg hxy.symm]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hjoint : ∫⁻ ω, ENNReal.ofReal (Real.exp (1 * (γ₁ * ((∑ k ∈ Finset.range m₁, W x k ω) / m₁) +
      γ₂ * ((∑ k ∈ Finset.range m₂, W y k ω) / m₂)))) ∂P = A ^ m₁ * B ^ m₂ := by
    simp_rw [ejoint]
    rw [ge1_lintegral_sum P F W hW, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
    simp only [he₁, he₂, hc, Function.Embedding.sectR_apply, if_true, if_neg hxy.symm,
      Finset.prod_const, Finset.card_range, hA, hB]
  rw [hjoint, hs1, hs2, ENNReal.log_mul_add, ENNReal.log_pow, ENNReal.log_pow]
  simp only [id]
  refine ⟨?_, ?_, ?_⟩ <;> trivial


