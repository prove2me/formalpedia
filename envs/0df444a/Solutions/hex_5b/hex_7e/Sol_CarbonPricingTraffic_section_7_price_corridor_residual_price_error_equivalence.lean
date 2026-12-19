-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_residual_price_error_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:18:26.703581+00:00
-- url     : https://prove2.me/submissions/1cabb604-6bb9-4ae6-8a70-16f1eab1a510

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz
import Theorems.hex_76.hex_91.Thm_CarbonPricingTraffic_section_7_price_corridor_price_error_certificate

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hint : ∀ j, lo j < ls j ∧ ls j < hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (l : J → ℝ) (hl : ∀ j, 0 ≤ l j) :
    κ * Real.sqrt (∑ j, (l j - ls j) ^ 2) ≤
        Real.sqrt (∑ j, (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2) ∧
      μ * Real.sqrt (∑ j, (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2) ≤
        (∑ j, ∑ ip, g j ip ^ 2) * Real.sqrt (∑ j, (l j - ls j) ^ 2) := by
  refine ⟨section_7_price_corridor_price_error_certificate N g B xs ls xstar lo hi hint hup hdown κ hκ l
    hl, ?_⟩
  have hbind : ∀ j, Inst.totalExt (Inst.constExt g) j xstar = B j := by
    intro j
    have h1 := hup j (hint j).1
    have h2 := hdown j (hint j).2
    linarith
  set C := ∑ j, ∑ ip, g j ip ^ 2 with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set D := ∑ j, (l j - ls j) ^ 2 with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set E := ∑ ip, (xs l ip - xstar ip) ^ 2 with hE
  set R := ∑ j, (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2 with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- emissions are Lipschitz in the flow
  have hRE : R ≤ C * E := by
    have hj : ∀ j, (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2 ≤ (∑ ip, g j ip ^ 2) * E := by
      intro j
      have hd : Inst.totalExt (Inst.constExt g) j (xs l) - B j =
          ∑ ip, g j ip * (xs l ip - xstar ip) := by
        rw [← hbind j]
        simp only [Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
      rw [hd]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    calc R ≤ ∑ j, (∑ ip, g j ip ^ 2) * E := Finset.sum_le_sum fun j _ => hj j
      _ = C * E := by rw [← Finset.sum_mul]
  -- flows are Lipschitz in the price (Lemma 4.1)
  have hEb : μ ^ 2 * E ≤ D * C := by
    have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g ls l xstar (xs l)
      hxstar (hxs _ hl)).2
    have h2 : ∑ ip, (∑ j, (l j - ls j) * g j ip) ^ 2 ≤ D * C := by
      calc ∑ ip, (∑ j, (l j - ls j) * g j ip) ^ 2
          ≤ ∑ ip, (D * ∑ j, g j ip ^ 2) :=
            Finset.sum_le_sum fun ip _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = D * ∑ ip, ∑ j, g j ip ^ 2 := by rw [Finset.mul_sum]
        _ = D * C := by rw [hC, Finset.sum_comm]
    change μ ^ 2 * E ≤ _ at h
    linarith
  have hsq : μ ^ 2 * R ≤ C ^ 2 * D := by
    have a1 : μ ^ 2 * R ≤ C * (μ ^ 2 * E) := by
      have := mul_le_mul_of_nonneg_left hRE (sq_nonneg μ)
      linarith [show μ ^ 2 * (C * E) = C * (μ ^ 2 * E) by ring]
    have a2 : C * (μ ^ 2 * E) ≤ C * (D * C) := mul_le_mul_of_nonneg_left hEb hC0
    linarith [show C * (D * C) = C ^ 2 * D by ring]
  calc μ * Real.sqrt R = Real.sqrt (μ ^ 2 * R) := by
        rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]
    _ ≤ Real.sqrt (C ^ 2 * D) := Real.sqrt_le_sqrt hsq
    _ = C * Real.sqrt D := by rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC0]
