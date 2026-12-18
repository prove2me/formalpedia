-- Prove2me | solution 1 for CarbonPricingTraffic.remark_4_1_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:03:51.344905+00:00
-- url     : https://prove2.me/submissions/086afdc0-e624-443b-8f39-86788ff18565

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_39.hex_26.Thm_CarbonPricingTraffic_lemma_4_1_monotone_costs

namespace CarbonPricingTraffic.Aux3

lemma lin_comb {κ : Type} [Fintype κ] (c u v : κ → ℝ) (a b : ℝ) :
    ∑ k, c k * (a * u k + b * v k) = a * ∑ k, c k * u k + b * ∑ k, c k * v k := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

lemma sum_update_mul {κ : Type} [Fintype κ] [DecidableEq κ] (f a : κ → ℝ) (j : κ) (v : ℝ) :
    ∑ k, Function.update f j v k * a k = ∑ k, f k * a k + (v - f j) * a j := by
  have : ∀ k, Function.update f j v k * a k = f k * a k + (if k = j then (v - f j) * a j else 0) := by
    intro k
    by_cases hk : k = j
    · subst hk; simp; ring
    · simp [hk]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma pricedCost_pair {N : Inst} {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (g : J → N.Flow → N.Flow) (price : J → ℝ) (x z : N.Flow) :
    ∑ ip, Inst.pricedCost τ g price x ip * z ip =
      ∑ ip, τ x ip * z ip + ∑ j, price j * ∑ ip, g j x ip * z ip := by
  simp only [Inst.pricedCost, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ip _ => by ring

end CarbonPricingTraffic.Aux3
namespace CarbonPricingTraffic.Aux4

open Inst

lemma wardrop_vi {N : Inst} (c x : N.Flow) (hx : x ∈ N.feasible)
    (hw : ∀ (i : N.I) (p q : N.P i), 0 < x ⟨i, p⟩ → c ⟨i, p⟩ ≤ c ⟨i, q⟩)
    (z : N.Flow) (hz : z ∈ N.feasible) : ∑ ip, c ip * x ip ≤ ∑ ip, c ip * z ip := by
  let μ : N.I → ℝ := fun i => Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => c ⟨i, p⟩)
  have hμle : ∀ ip : N.Path, μ ip.1 ≤ c ip := fun ip =>
    Finset.inf'_le (fun p : N.P ip.1 => c ⟨ip.1, p⟩) (Finset.mem_univ ip.2)
  have hμeq : ∀ ip : N.Path, c ip * x ip = μ ip.1 * x ip := by
    intro ⟨i, p⟩
    rcases (hx.1 ⟨i, p⟩).lt_or_eq with h | h
    · have h1 : c ⟨i, p⟩ ≤ μ i := Finset.le_inf' _ _ (fun q _ => hw i p q h)
      rw [le_antisymm h1 (hμle ⟨i, p⟩)]
    · rw [← h]; simp
  have hsum : ∀ w : N.Flow, w ∈ N.feasible → ∑ ip, μ ip.1 * w ip = ∑ i, μ i * N.d i := by
    intro w hw
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hw.2 i, Finset.mul_sum]
  calc ∑ ip, c ip * x ip = ∑ ip, μ ip.1 * x ip := Finset.sum_congr rfl fun ip _ => hμeq ip
    _ = ∑ ip, μ ip.1 * z ip := by rw [hsum x hx, hsum z hz]
    _ ≤ ∑ ip, c ip * z ip :=
      Finset.sum_le_sum fun ip _ => mul_le_mul_of_nonneg_right (hμle ip) (hz.1 ip)

lemma sum_sub_mul {κ : Type} [Fintype κ] (c u v : κ → ℝ) :
    ∑ k, c k * (u k - v k) = ∑ k, c k * u k - ∑ k, c k * v k := by
  simp only [mul_sub, Finset.sum_sub_distrib]

end CarbonPricingTraffic.Aux4

open CarbonPricingTraffic CarbonPricingTraffic.Aux3 CarbonPricingTraffic.Aux4 in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) (w : J → ℝ) (α₁ α₂ : ℝ) (hα : α₁ < α₂) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g0) (α₁ • w))
    (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g0) (α₂ • w)) :
    (0 ≤ ∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip) ∧
      ∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip) ≤
        (α₂ - α₁) * (∑ j, w j * Inst.totalExt (Inst.constExt g0) j x₁ -
          ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x₂) ∧
      ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x₂ ≤
        ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x₁) ∧
    (α₁ * (∑ j, w j * Inst.totalExt (Inst.constExt g0) j x₁ -
        ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x₂) ≤ ∑ ip, τ x₁ ip * (x₂ ip - x₁ ip) ∧
      (0 ≤ α₁ → 0 ≤ ∑ ip, τ x₁ ip * (x₂ ip - x₁ ip))) := by
  set Gt : N.Flow → ℝ := fun x => ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x with hGt
  have L := (lemma_4_1_monotone_costs N τ hmon g0 (α₁ • w) (α₂ • w) x₁ x₂ hx₁ hx₂).1
  have e1 : ∑ j, ((α₂ • w) j - (α₁ • w) j) * (Inst.totalExt (Inst.constExt g0) j x₂ -
      Inst.totalExt (Inst.constExt g0) j x₁) = (α₂ - α₁) * (Gt x₂ - Gt x₁) := by
    simp only [hGt, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e1] at L
  have hm := hmon x₂ hx₂.1 x₁ hx₁.1
  have hd : 0 < α₂ - α₁ := sub_pos.2 hα
  have hG : Gt x₂ ≤ Gt x₁ := by
    by_contra h
    push Not at h
    nlinarith
  refine ⟨⟨hm, by nlinarith, hG⟩, ?_⟩
  have A := wardrop_vi _ x₁ hx₁.1 hx₁.2 x₂ hx₂.1
  rw [pricedCost_pair, pricedCost_pair] at A
  have e2 : ∑ j, (α₁ • w) j * ∑ ip, Inst.constExt g0 j x₁ ip * x₂ ip = α₁ * Gt x₂ := by
    simp only [hGt, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Inst.totalExt, Inst.constExt]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e3 : ∑ j, (α₁ • w) j * ∑ ip, Inst.constExt g0 j x₁ ip * x₁ ip = α₁ * Gt x₁ := by
    simp only [hGt, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Inst.totalExt, Inst.constExt]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e2, e3] at A
  have e4 : ∑ ip, τ x₁ ip * (x₂ ip - x₁ ip) = ∑ ip, τ x₁ ip * x₂ ip - ∑ ip, τ x₁ ip * x₁ ip :=
    sum_sub_mul _ _ _
  have hA : α₁ * (Gt x₁ - Gt x₂) ≤ ∑ ip, τ x₁ ip * (x₂ ip - x₁ ip) := by rw [e4]; linarith
  refine ⟨hA, fun h0 => le_trans (mul_nonneg h0 (sub_nonneg.2 hG)) hA⟩
