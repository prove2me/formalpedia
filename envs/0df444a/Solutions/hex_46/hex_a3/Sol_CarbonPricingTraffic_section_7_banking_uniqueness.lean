-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_banking_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:46:58.977404+00:00
-- url     : https://prove2.me/submissions/9158c9f2-af77-4d0b-a2aa-e6068b62fb58

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_7e.hex_35.Thm_CarbonPricingTraffic_section_7_intertemporal_banking_vi

open CarbonPricingTraffic in
theorem solution {S : Type} [Fintype S] (N : S → Inst)
    (τ : ∀ s, (N s).Flow → (N s).Flow)
    (hmon : ∀ s, ∀ u ∈ (N s).feasible, ∀ v ∈ (N s).feasible,
      0 ≤ ∑ ip, (τ s u ip - τ s v ip) * (u ip - v ip))
    (g0 : ∀ s, (N s).Path → ℝ) (B t₁ t₂ : ℝ) (x₁ x₂ : ∀ s, (N s).Flow)
    (ht₁ : 0 ≤ t₁) (hx₁ : ∀ s, x₁ s ∈ (N s).WE1 (τ s) (g0 s) t₁)
    (hB₁ : ∑ s, (N s).G1 (g0 s) (x₁ s) ≤ B) (hc₁ : t₁ * (B - ∑ s, (N s).G1 (g0 s) (x₁ s)) = 0)
    (ht₂ : 0 ≤ t₂) (hx₂ : ∀ s, x₂ s ∈ (N s).WE1 (τ s) (g0 s) t₂)
    (hB₂ : ∑ s, (N s).G1 (g0 s) (x₂ s) ≤ B) (hc₂ : t₂ * (B - ∑ s, (N s).G1 (g0 s) (x₂ s)) = 0) :
    (∀ s, ∑ ip, (τ s (x₁ s) ip - τ s (x₂ s) ip) * (x₁ s ip - x₂ s ip) = 0) ∧
    ((∀ s, ∀ u ∈ (N s).feasible, ∀ v ∈ (N s).feasible, u ≠ v →
        0 < ∑ ip, (τ s u ip - τ s v ip) * (u ip - v ip)) → x₁ = x₂) := by
  have a := (section_7_intertemporal_banking_vi N τ g0 B t₁ ht₁ x₁ hx₁ hB₁ hc₁ x₂
    (fun s => (hx₂ s).1) hB₂).1
  have b := (section_7_intertemporal_banking_vi N τ g0 B t₂ ht₂ x₂ hx₂ hB₂ hc₂ x₁
    (fun s => (hx₁ s).1) hB₁).1
  have hnn : ∀ s, 0 ≤ ∑ ip, (τ s (x₁ s) ip - τ s (x₂ s) ip) * (x₁ s ip - x₂ s ip) :=
    fun s => hmon s _ (hx₁ s).1 _ (hx₂ s).1
  have htot : ∑ s, ∑ ip, (τ s (x₁ s) ip - τ s (x₂ s) ip) * (x₁ s ip - x₂ s ip) =
      -(∑ s, ∑ ip, τ s (x₁ s) ip * (x₂ s ip - x₁ s ip)) -
        ∑ s, ∑ ip, τ s (x₂ s) ip * (x₁ s ip - x₂ s ip) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ip _ => by ring
  have hle : ∑ s, ∑ ip, (τ s (x₁ s) ip - τ s (x₂ s) ip) * (x₁ s ip - x₂ s ip) ≤ 0 := by
    rw [htot]; linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hnn s).1
    (le_antisymm hle (Finset.sum_nonneg fun s _ => hnn s))
  refine ⟨fun s => hzero s (Finset.mem_univ s), fun hstrict => ?_⟩
  funext s
  by_contra hne
  have := hstrict s _ (hx₁ s).1 _ (hx₂ s).1 hne
  rw [hzero s (Finset.mem_univ s)] at this
  exact lt_irrefl _ this
