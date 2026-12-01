-- Prove2me | solution 1 for RetailerLedMarketplaces.CapacityAllocation.marginal_profit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:09:25.18116+00:00
-- url     : https://prove2.me/submissions/16508702-ceb6-4b88-ba8a-ebca34ea993c

import Theorems.hex_86.hex_e2.Thm_RetailerLedMarketplaces_CapacityAllocation_pricing_continuation
import Theorems.hex_29.hex_d4.Thm_RetailerLedMarketplaces_CapacityAllocation_seller_entry
import Theorems.hex_bb.hex_83.Thm_RetailerLedMarketplaces_CapacityAllocation_profit_decomposition

open MeasureTheory Set RetailerMarketplace.Entry
noncomputable section
attribute [local instance] Classical.propDecidable

namespace RLMMarginalAux
open RetailerLedMarketplaces.CapacityAllocation

lemma formula (p : Parameters) (hsteer : 1 / 2 ≤ p.lam) (hfee : p.f < 1) (v : ℝ)
    (hv : sellerThresholdReal p ≤ v) :
    entryGain p v = marginalFormula p.c p.f p.lam v := by
  have l1 : p.lam ≤ 1 := p.steering_range.2
  have f0 : 0 ≤ p.f := p.fee_range.1
  have c0 : 0 ≤ p.c := p.cost_nonneg
  have h1f : 0 < 1 - p.f := by linarith
  have hD : 0 < 1 - p.f * (1 - p.lam) := by nlinarith
  unfold sellerThresholdReal vT at hv
  rw [div_le_iff₀ h1f] at hv
  have hcv : p.c ≤ v := by nlinarith
  have hV : Viable p v := by unfold Viable; linarith
  have hr := RetailerLedMarketplaces.CapacityAllocation.pricing_continuation p v hcv
  have h11 := (hr.2.2.2.2.1 hV).2.2.2.2.2.2.2.1
  have h01 := (hr.2.2.2.2.1 hV).2.2.2.1
  have hs : safePrice p v = pbarT p.c p.f p.lam v := by
    unfold safePrice; rw [if_neg hD.ne']
  unfold entryGain marginalFormula
  rw [h11, h01, hs, piSBT_M, pbarT]
  have hD' : 1 - p.f * (1 - p.lam) ≠ 0 := hD.ne'
  have h1f' : 1 - p.f ≠ 0 := h1f.ne'
  rw [eq_div_iff hD']
  have hN : (p.lam * v + p.c * (1 - p.lam)) / (1 - p.f * (1 - p.lam)) *
      (1 - p.f * (1 - p.lam)) = p.lam * v + p.c * (1 - p.lam) := div_mul_cancel₀ _ hD'
  have hT : (v - p.c / (1 - p.f)) * (1 - p.f) = (1 - p.f) * v - p.c := by
    rw [sub_mul, div_mul_cancel₀ _ h1f']; ring
  linear_combination (1 - p.lam) * p.f * hN - (p.lam - p.f * (1 - p.lam)) * hT

end RLMMarginalAux

open RLMMarginalAux RetailerLedMarketplaces.CapacityAllocation in
theorem solution (p : Parameters) (hsteer : 1 / 2 ≤ p.lam) (hfee : p.f < 1) :
    0 < 1 - p.f * (1 - p.lam) ∧ 0 < p.lam - p.f * (1 - p.lam) ∧
    (∀ v ∈ Ici (sellerThresholdReal p),
      entryGain p v = marginalFormula p.c p.f p.lam v ∧ 0 ≤ entryGain p v) ∧
    entryGain p (sellerThresholdReal p) = 0 ∧
    (∀ v : ℝ, sellerThresholdReal p < v → 0 < entryGain p v) ∧
    StrictMonoOn (entryGain p) (Ici (sellerThresholdReal p)) ∧
    (∀ f₁ f₂ v : ℝ, 0 ≤ f₁ → f₁ ≤ f₂ → f₂ < 1 → p.c ≤ (1 - f₂) * v →
      marginalFormula p.c f₂ p.lam v ≤ marginalFormula p.c f₁ p.lam v ∧
      (f₁ < f₂ → 0 < v → marginalFormula p.c f₂ p.lam v < marginalFormula p.c f₁ p.lam v)) ∧
    (∀ (d : ProductLaw p.c) (e a : Set ℝ), MeasurableSet e → e ⊆ Ici p.c →
      MeasurableSet a → a ⊆ Ici p.c →
      Measurable (fun v => outcomeM p v (decide (v ∈ a)) (decide (v ∈ e))) ∧
      (∀ v ∈ Ici p.c, 0 ≤ outcomeM p v (decide (v ∈ a)) (decide (v ∈ e)))) ∧
    ∀ (d : ProductLaw p.c) (a : Set ℝ), MeasurableSet a → a ⊆ Ici p.c →
      totalProfit p d (sellerEntry p) a = baselineProfit p d + incrementalProfit p d a := by
  have l1 : p.lam ≤ 1 := p.steering_range.2
  have f0 : 0 ≤ p.f := p.fee_range.1
  have c0 : 0 ≤ p.c := p.cost_nonneg
  have h1f : 0 < 1 - p.f := by linarith
  have hD : 0 < 1 - p.f * (1 - p.lam) := by nlinarith
  have hN : 0 < p.lam - p.f * (1 - p.lam) := by nlinarith
  set K := (1 - p.f) * (p.lam - p.f * (1 - p.lam)) / (1 - p.f * (1 - p.lam)) with hK
  have hKpos : 0 < K := div_pos (mul_pos h1f hN) hD
  have hlin : ∀ v ∈ Ici (sellerThresholdReal p), entryGain p v = (v - sellerThresholdReal p) * K := by
    intro v hv
    rw [formula p hsteer hfee v hv, marginalFormula, hK, sellerThresholdReal, vT, mul_div_assoc]
  refine ⟨hD, hN, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    refine ⟨formula p hsteer hfee v hv, ?_⟩
    rw [hlin v hv]
    exact mul_nonneg (sub_nonneg.2 hv) hKpos.le
  · rw [hlin _ (le_refl (sellerThresholdReal p) : sellerThresholdReal p ∈ Ici (sellerThresholdReal p)), sub_self, zero_mul]
  · intro v hv
    rw [hlin v (le_of_lt hv)]
    exact mul_pos (sub_pos.2 hv) hKpos
  · intro x hx y hy hxy
    rw [hlin x hx, hlin y hy]
    exact mul_lt_mul_of_pos_right (by linarith) hKpos
  · intro f₁ f₂ v hf1 hf12 hf2 hcv
    have h2 : 0 < 1 - f₂ := by linarith
    have hv0 : 0 ≤ v := by
      by_contra h; push Not at h; nlinarith
    have hA2 : 0 ≤ (1 - f₂) * v - p.c := by linarith
    have hD1 : 0 < 1 - f₁ * (1 - p.lam) := by nlinarith
    have hD2 : 0 < 1 - f₂ * (1 - p.lam) := by nlinarith
    have hN1 : 0 < p.lam - f₁ * (1 - p.lam) := by nlinarith
    have hMF : ∀ g : ℝ, g < 1 → marginalFormula p.c g p.lam v =
        ((1 - g) * v - p.c) * (p.lam - g * (1 - p.lam)) / (1 - g * (1 - p.lam)) := by
      intro g hg
      have : (1 - g) ≠ 0 := by linarith
      unfold marginalFormula
      congr 1
      field_simp
    rw [hMF f₂ hf2, hMF f₁ (by linarith)]
    have key : ((1 - f₁) * v - p.c) * (p.lam - f₁ * (1 - p.lam)) * (1 - f₂ * (1 - p.lam)) -
        ((1 - f₂) * v - p.c) * (p.lam - f₂ * (1 - p.lam)) * (1 - f₁ * (1 - p.lam)) =
        (f₂ - f₁) * v * (p.lam - f₁ * (1 - p.lam)) * (1 - f₂ * (1 - p.lam)) +
          ((1 - f₂) * v - p.c) * (1 - p.lam) ^ 2 * (f₂ - f₁) := by ring
    have hsub : 0 ≤ f₂ - f₁ := by linarith
    constructor
    · rw [div_le_div_iff₀ hD2 hD1]
      have : 0 ≤ (f₂ - f₁) * v * (p.lam - f₁ * (1 - p.lam)) * (1 - f₂ * (1 - p.lam)) +
          ((1 - f₂) * v - p.c) * (1 - p.lam) ^ 2 * (f₂ - f₁) := by positivity
      linarith
    · intro hlt hvpos
      rw [div_lt_div_iff₀ hD2 hD1]
      have : 0 < (f₂ - f₁) * v * (p.lam - f₁ * (1 - p.lam)) * (1 - f₂ * (1 - p.lam)) := by
        have := sub_pos.2 hlt; positivity
      have : 0 ≤ ((1 - f₂) * v - p.c) * (1 - p.lam) ^ 2 * (f₂ - f₁) := by positivity
      linarith
  · intro d e a he hec ha hac
    have := (RetailerLedMarketplaces.CapacityAllocation.profit_decomposition p hsteer d e he
      hec).2.2 a ha hac
    exact ⟨this.1, this.2.1⟩
  · intro d a ha hac
    have hse := RetailerLedMarketplaces.CapacityAllocation.seller_entry p
    have := (RetailerLedMarketplaces.CapacityAllocation.profit_decomposition p hsteer d
      (sellerEntry p) hse.1 hse.2.1).2.2 a ha hac
    rw [this.2.2]
    rfl
