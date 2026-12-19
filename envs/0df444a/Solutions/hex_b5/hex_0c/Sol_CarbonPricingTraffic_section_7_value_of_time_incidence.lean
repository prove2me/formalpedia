-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_value_of_time_incidence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:43:49.459884+00:00
-- url     : https://prove2.me/submissions/bb7e9a28-e1b1-4166-9eaa-bd50cf89e4ee

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution {I R : Type} [Fintype I] [Fintype R] [Nonempty R]
    (d : I → ℝ) (hd : ∀ i, 0 < d i) (α : I → ℝ) (hα : ∀ i, 0 < α i) (e : R → ℝ)
    (he : ∀ r, 0 ≤ e r) :
    let N : Inst := { I := I, P := fun _ => R, d := d, d_pos := hd }
    ∀ (T : N.Flow → R → ℝ) (lam : ℝ), 0 ≤ lam →
      ∀ x ∈ N.WE1 (fun x ip => T x ip.2) (fun ip => e ip.2 / α ip.1) lam,
      (∀ r, 0 ≤ T x r) →
      ∀ i k : I, α k < α i → ∀ r s : R, 0 < x ⟨i, r⟩ → 0 < x ⟨k, s⟩ →
        T x r + lam * e r / α i ≤ T x s + lam * e s / α k ∧
        α k * T x s + lam * e s ≤ α i * T x r + lam * e r ∧
        (α i - α k) * T x r ≤ (α i * T x r + lam * e r) - (α k * T x s + lam * e s) ∧
        (α i * T x r + lam * e r) - (α k * T x s + lam * e s) ≤ (α i - α k) * T x s := by
  intro N T lam hlam x hx hT i k hik r s hr hs
  obtain ⟨-, hw⟩ := hx
  have hc : ∀ (j : I) (q : R), Inst.pricedCost (fun x ip => T x ip.2)
      (N.single (fun ip => e ip.2 / α ip.1)) (fun _ => lam) x ⟨j, q⟩ = T x q + lam * (e q / α j) := by
    intro j q
    simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton]
  have hαi := hα i
  have hαk := hα k
  have w1 := hw i r s hr
  have w2 := hw k s r hs
  change Inst.pricedCost _ _ _ x ⟨i, r⟩ ≤ Inst.pricedCost _ _ _ x ⟨i, s⟩ at w1
  change Inst.pricedCost _ _ _ x ⟨k, s⟩ ≤ Inst.pricedCost _ _ _ x ⟨k, r⟩ at w2
  rw [hc, hc] at w1 w2
  have m1 := mul_le_mul_of_nonneg_left w1 hαi.le
  have m2 := mul_le_mul_of_nonneg_left w2 hαk.le
  have f : ∀ (a : ℝ) (q : R), 0 < a → a * (T x q + lam * (e q / a)) = a * T x q + lam * e q := by
    intro a q ha
    field_simp
  rw [f _ _ hαi, f _ _ hαi] at m1
  rw [f _ _ hαk, f _ _ hαk] at m2
  have up : (α i * T x r + lam * e r) - (α k * T x s + lam * e s) ≤ (α i - α k) * T x s := by
    linarith
  have lo : (α i - α k) * T x r ≤ (α i * T x r + lam * e r) - (α k * T x s + lam * e s) := by
    linarith
  refine ⟨?_, ?_, lo, up⟩
  · have hdiv : lam * e s / α i ≤ lam * e s / α k :=
      div_le_div_of_nonneg_left (mul_nonneg hlam (he s)) hαk hik.le
    have : T x r + lam * e r / α i ≤ T x s + lam * e s / α i := by
      rw [mul_div_assoc, mul_div_assoc]; exact w1
    linarith
  · have : 0 ≤ (α i - α k) * T x r := mul_nonneg (by linarith) (hT r)
    linarith
