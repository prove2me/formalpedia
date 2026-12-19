-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_price_error_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:15:34.447702+00:00
-- url     : https://prove2.me/submissions/c1b186ca-b695-4728-b8c2-d6da4b5985d7

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (ls : J → ℝ) (xstar : N.Flow)
    (lo hi : J → ℝ) (hint : ∀ j, lo j < ls j ∧ ls j < hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (l : J → ℝ) (hl : ∀ j, 0 ≤ l j) :
    κ * Real.sqrt (∑ j, (l j - ls j) ^ 2) ≤
      Real.sqrt (∑ j, (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2) := by
  -- strictly inside the corridor, the budgets are met with equality
  have hbind : ∀ j, Inst.totalExt (Inst.constExt g) j xstar = B j := by
    intro j
    have h1 := hup j (hint j).1
    have h2 := hdown j (hint j).2
    linarith
  set D := ∑ j, (l j - ls j) ^ 2 with hD
  set R := ∑ j, (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2 with hR
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : κ * D ≤ -∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) - B j) := by
    have := hκ l hl
    simp only [hbind] at this
    linarith
  have h2 : -∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ≤
      Real.sqrt D * Real.sqrt R := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => -(l j - ls j))
      (fun j => Inst.totalExt (Inst.constExt g) j (xs l) - B j)
    simp only [neg_sq, neg_mul, Finset.sum_neg_distrib] at h
    exact h
  have hsD : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD0
  rcases eq_or_lt_of_le (Real.sqrt_nonneg D) with h0 | hp
  · rw [← h0, mul_zero]; exact Real.sqrt_nonneg _
  · have h3 : Real.sqrt D * (κ * Real.sqrt D) ≤ Real.sqrt D * Real.sqrt R := by
      have e : Real.sqrt D * (κ * Real.sqrt D) = κ * D := by
        rw [show Real.sqrt D * (κ * Real.sqrt D) = κ * (Real.sqrt D * Real.sqrt D) by ring, hsD]
      linarith
    exact le_of_mul_le_mul_left h3 hp
