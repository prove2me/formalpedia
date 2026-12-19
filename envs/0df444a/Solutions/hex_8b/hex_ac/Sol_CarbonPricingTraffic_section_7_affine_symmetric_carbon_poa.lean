-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_symmetric_carbon_poa
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:35:02.158354+00:00
-- url     : https://prove2.me/submissions/2cfcf1f7-cc99-4ce6-aac6-b293b012a15f

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_ae.hex_ca.Thm_CarbonPricingTraffic_smoothness_poa_bound
import Theorems.hex_29.hex_ed.Thm_CarbonPricingTraffic_lemma_3_1

open CarbonPricingTraffic Matrix in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ) (hsym : ∀ p q, A p q = A q p)
    (hpsd : ∀ z : N.Flow, 0 ≤ ∑ p, z p * ∑ q, A p q * z q) (hb : ∀ p, 0 ≤ b p)
    (hg : ∀ p, 0 ≤ g0 p) (σ : ℝ) (hσ : 0 ≤ σ) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    (∀ x y : N.Flow, (∀ p, 0 ≤ x p) → (∀ p, 0 ≤ y p) →
      ∑ p, (τ x p - τ y p) * y p ≤ 1 / 4 * ∑ p, τ x p * x p) ∧
    ∀ x ∈ N.WE1 τ g0 σ, ∀ y ∈ N.feasible,
      ∑ p, τ x p * x p + σ * N.G1 g0 x ≤ 4 / 3 * (∑ p, τ y p * y p + σ * N.G1 g0 y) := by
  intro τ
  let M : Matrix N.Path N.Path ℝ := A
  have hMsym : Mᵀ = M := by ext p q; exact hsym q p
  have hcomm : ∀ u v : N.Flow, u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
    intro u v
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMsym, dotProduct_comm]
  -- β-inequality for the quadratic part
  have key : ∀ x y : N.Flow, y ⬝ᵥ (M *ᵥ x) - y ⬝ᵥ (M *ᵥ y) ≤ 1 / 4 * (x ⬝ᵥ (M *ᵥ x)) := by
    intro x y
    have h : 0 ≤ ((1 / 2 : ℝ) • x - y) ⬝ᵥ (M *ᵥ ((1 / 2 : ℝ) • x - y)) := hpsd _
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
    have := hcomm x y
    nlinarith
  have hτlin : ∀ x y : N.Flow, ∑ p, (τ x p - τ y p) * y p = y ⬝ᵥ (M *ᵥ x) - y ⬝ᵥ (M *ᵥ y) := by
    intro x y
    simp only [τ, dotProduct, Matrix.mulVec, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hτx : ∀ x : N.Flow, (∀ p, 0 ≤ x p) → x ⬝ᵥ (M *ᵥ x) ≤ ∑ p, τ x p * x p := by
    intro x hx
    have e : ∑ p, τ x p * x p = x ⬝ᵥ (M *ᵥ x) + ∑ p, b p * x p := by
      simp only [τ, dotProduct, Matrix.mulVec, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [e]
    have : 0 ≤ ∑ p, b p * x p := Finset.sum_nonneg fun p _ => mul_nonneg (hb p) (hx p)
    linarith
  have part1 : ∀ x y : N.Flow, (∀ p, 0 ≤ x p) → (∀ p, 0 ≤ y p) →
      ∑ p, (τ x p - τ y p) * y p ≤ 1 / 4 * ∑ p, τ x p * x p := by
    intro x y hx _
    rw [hτlin]
    have := key x y
    have := hτx x hx
    linarith
  refine ⟨part1, fun x hx y hy => ?_⟩
  -- the priced cost
  set c : N.Flow → N.Flow := Inst.pricedCost τ (N.single g0) (fun _ => σ) with hcdef
  have hc : ∀ z ip, c z ip = τ z ip + σ * g0 ip := by
    intro z ip
    simp only [hcdef, Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton]
  have hcxx : ∀ z : N.Flow, ∑ p, c z p * z p = ∑ p, τ z p * z p + σ * N.G1 g0 z := by
    intro z
    simp only [hc, Inst.G1, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hβc : ∀ u ∈ N.feasible, ∀ v ∈ N.feasible,
      ∑ p, (c u p - c v p) * v p ≤ 1 / 4 * ∑ p, c u p * u p := by
    intro u hu v hv
    have e : ∑ p, (c u p - c v p) * v p = ∑ p, (τ u p - τ v p) * v p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hc, hc]; ring
    rw [e, hcxx]
    have h1 := part1 u v hu.1 hv.1
    have h2 : 0 ≤ σ * N.G1 g0 u :=
      mul_nonneg hσ (Finset.sum_nonneg fun p _ => mul_nonneg (hg p) (hu.1 p))
    linarith
  have hx' : N.IsWardrop c x := hx
  have hvi := (lemma_3_1 N c x hx'.1).1 hx'
  have hsmooth := (smoothness_poa_bound N.feasible c 1 (1 / 4) one_pos (by norm_num)).2 hβc
  have hbound := ((smoothness_poa_bound N.feasible c 1 (1 / 4) one_pos (by norm_num)).1
    hsmooth x hx'.1 hvi y hy).2.2.2
  rw [hcxx, hcxx] at hbound
  have : (1 : ℝ) / (1 - 1 / 4) = 4 / 3 := by norm_num
  rw [this] at hbound
  exact hbound
