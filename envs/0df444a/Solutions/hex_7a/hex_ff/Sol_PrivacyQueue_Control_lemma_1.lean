-- Prove2me | solution 1 for PrivacyQueue.Control.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:18:54.86342+00:00
-- url     : https://prove2.me/submissions/cd2652c3-0909-48c6-9eea-d0fb761d6fd5

import Mathlib
import Definitions.hex_c8.hex_02.Def_PrivacyQueue_Control_Model

open PrivacyQueue.Control

theorem solution (P : Params) (hS : P.Standing) (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    Ud P γ = P.R - P.c *
      (P.α / (P.mu - P.α * P.lam * γ) +
       P.σ * (1 - P.α) * (P.mu + P.lam * P.α * (P.σ - 1)) /
         ((P.σ * P.mu - P.lam * (1 + P.α * (P.σ - 1))) *
          (P.σ * P.mu - P.lam * (P.α * P.σ + (1 - γ) * (1 - P.α))))) ∧
    Uw P γ = P.R - P.c *
      ((P.σ * (1 + P.α * (P.σ - 1)) * P.mu -
          P.lam * P.α * (P.α - 1) * (P.σ - 1) * (P.σ + γ - 1)) /
        (P.σ * (P.mu - P.lam * P.α * γ) *
          (P.σ * P.mu - P.lam * (P.α * P.σ + (1 - γ) * (1 - P.α))))) := by
  obtain ⟨hmu, hσ, -, ha0, ha1, hl, hlm, -, -⟩ := hS
  obtain ⟨hg0, hg1⟩ := hγ
  have hk : 0 < 1 + P.α * (P.σ - 1) := by
    rcases ha1.lt_or_eq with h | h
    · nlinarith [mul_nonneg ha0 hσ.le]
    · rw [h]; linarith
  have h3 : 0 < P.σ * P.mu - P.lam * (1 + P.α * (P.σ - 1)) := by
    unfold Params.mubar at hlm
    rw [lt_div_iff₀ hk] at hlm
    linarith
  have hal : P.α * P.lam < P.mu := by
    have : P.α * P.lam * P.σ < P.mu * P.σ := by nlinarith
    exact lt_of_mul_lt_mul_right this hσ.le
  have h1 : 0 < P.mu - P.α * P.lam * γ := by nlinarith [mul_nonneg ha0 hl.le]
  have h1' : 0 < P.mu - P.lam * P.α * γ := by linarith [h1]
  have h2 : 0 < P.σ * P.mu - P.lam * (P.α * P.σ + (1 - γ) * (1 - P.α)) := by
    nlinarith [mul_nonneg (mul_nonneg hl.le hg0) (sub_nonneg.2 ha1)]
  have hsm : 0 < P.σ * P.mu := mul_pos hσ hmu
  have hRN : 0 < P.α * P.σ + (1 - P.α) := by linarith
  have hRN' : P.α * (1 / P.mu) + (1 - P.α) * (1 / (P.σ * P.mu)) ≠ 0 := by
    rw [show P.α * (1 / P.mu) + (1 - P.α) * (1 / (P.σ * P.mu))
        = (P.α * P.σ + (1 - P.α)) / (P.σ * P.mu) by field_simp]
    positivity
  have e1 : 1 - rhoH P γ = (P.mu - P.α * P.lam * γ) / P.mu := by
    unfold rhoH; field_simp
  have e2 : 1 - rhoH P γ - rhoN P γ =
      (P.σ * P.mu - P.lam * (P.α * P.σ + (1 - γ) * (1 - P.α))) / (P.σ * P.mu) := by
    unfold rhoH rhoN; field_simp; ring
  have e3 : 1 - rhoH P γ - rhoN P γ - rhoL P γ =
      (P.σ * P.mu - P.lam * (1 + P.α * (P.σ - 1))) / (P.σ * P.mu) := by
    unfold rhoH rhoN rhoL; field_simp; ring
  have hRNv : RN P = (P.α * P.σ ^ 2 + (1 - P.α)) / (P.σ * P.mu * (P.α * P.σ + (1 - P.α))) := by
    unfold RN; field_simp
  have n1 : P.mu - P.α * γ * P.lam ≠ 0 := by linarith
  have n2 : P.mu * P.σ - P.lam * (1 + P.α * (P.σ - 1)) ≠ 0 := by linarith
  have n3 : P.mu * P.σ - P.lam * (P.α * P.σ + (1 - P.α) * (1 - γ)) ≠ 0 := by nlinarith
  have n4 : P.mu * P.σ - P.lam * (P.α * P.σ + (1 - γ) * (1 - P.α)) ≠ 0 := by nlinarith
  refine ⟨?_, ?_⟩
  · unfold Ud WH WL PriorityQueue3.waitH PriorityQueue3.waitL
    simp only [Params.queue]
    rw [e3, e2, e1, hRNv]
    unfold rhoH rhoN rhoL BH BL RH RL
    congr 1; congr 1
    field_simp
    ring
  · unfold Uw WN PriorityQueue3.waitN
    simp only [Params.queue]
    rw [e2, e1, hRNv]
    unfold rhoH rhoN BN RH
    congr 1; congr 1
    field_simp
    ring
