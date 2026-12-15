-- Prove2me | solution 1 for PetzFisher.partialDeriv_comp_linear
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:11:37.718051+00:00
-- url     : https://prove2.me/submissions/670f9d58-63c8-4b22-8870-6b36b7159628

import Mathlib
import Definitions.hex_ac.hex_90.Def_PetzFisher_partialDeriv
import Definitions.hex_a0.hex_28.Def_PetzFisher_scoreOperator

open scoped Matrix ComplexOrder
open PetzFisher

theorem solution {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {k : ℕ} (β : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ)
    (G : Set (Fin k → ℝ)) (hG : IsOpen G) (ρ : (Fin k → ℝ) → Matrix I I ℂ)
    (hdiff : ∀ a b, DifferentiableOn ℝ (fun θ => ρ θ a b) G) :
    (∀ a b, DifferentiableOn ℝ (fun θ => β (ρ θ) a b) G) ∧
    (∀ θ ∈ G, ∀ i : Fin k, partialDeriv (fun θ' => β (ρ θ')) θ i = β (partialDeriv ρ θ i)) ∧
    (∀ (f : ℝ → ℝ), ∀ θ ∈ G, ∀ i : Fin k,
      scoreOperator f (fun θ' => β (ρ θ')) θ i =
        QAlgorithms.Papers.Independent.Bridge50.P31.inverseMetric f (β (ρ θ))
          (β (partialDeriv ρ θ i))) := by
  have key : ∀ (M : Matrix I I ℂ) (a b : J),
      β M a b = ∑ c, ∑ d, M c d * β (Matrix.single c d (1:ℂ)) a b := by
    intro M a b
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    have h1 : ∀ c d, Matrix.single c d (M c d) = M c d • Matrix.single c d (1:ℂ) := by
      intro c d; simp [Matrix.smul_single]
    simp only [map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [h1 c d, map_smul, Matrix.smul_apply, smul_eq_mul]
  have hd : ∀ a b, DifferentiableOn ℝ (fun θ => β (ρ θ) a b) G := by
    intro a b
    have : (fun θ => β (ρ θ) a b) = fun θ => ∑ c, ∑ d, ρ θ c d * β (Matrix.single c d (1:ℂ)) a b := by
      funext θ; exact key _ a b
    rw [this]
    refine DifferentiableOn.fun_sum fun c _ => DifferentiableOn.fun_sum fun d _ => ?_
    exact (hdiff c d).mul_const _
  have hpd : ∀ θ ∈ G, ∀ i : Fin k, partialDeriv (fun θ' => β (ρ θ')) θ i = β (partialDeriv ρ θ i) := by
    intro θ hθ i
    funext a b
    have hc : ∀ c d, DifferentiableAt ℝ (fun θ => ρ θ c d) θ := fun c d =>
      (hdiff c d).differentiableAt (hG.mem_nhds hθ)
    have : (fun θ' => β (ρ θ') a b) = fun θ => ∑ c, ∑ d, ρ θ c d * β (Matrix.single c d (1:ℂ)) a b := by
      funext θ; exact key _ a b
    rw [key (partialDeriv ρ θ i) a b]
    simp only [partialDeriv]
    rw [this]
    rw [fderiv_fun_sum (fun c _ => DifferentiableAt.fun_sum fun d _ => (hc c d).mul_const _)]
    simp only [ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [fderiv_fun_sum (fun d _ => (hc c d).mul_const _)]
    simp only [ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [fderiv_mul_const (hc c d)]
    simp [mul_comm]
  exact ⟨hd, hpd, fun f θ hθ i => by simp only [scoreOperator, hpd θ hθ i]⟩
