-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_abatement_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:00:58.465567+00:00
-- url     : https://prove2.me/submissions/2c7bb734-359f-43eb-bf6a-ca5cd4d48b7f

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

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
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (l₁ l₂ : ℝ) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE1 τ g0 l₁) (hx₂ : x₂ ∈ N.WE1 τ g0 l₂) :
    (l₁ * (N.G1 g0 x₁ - N.G1 g0 x₂) ≤ ∑ ip, τ x₁ ip * (x₂ ip - x₁ ip) ∧
      ∑ ip, τ x₁ ip * (x₂ ip - x₁ ip) ≤ ∑ ip, τ x₂ ip * (x₂ ip - x₁ ip) ∧
      ∑ ip, τ x₂ ip * (x₂ ip - x₁ ip) ≤ l₂ * (N.G1 g0 x₁ - N.G1 g0 x₂)) ∧
    ((∀ x ∈ N.feasible, ∀ y ∈ N.feasible, τ x = τ y) →
      l₁ * (N.G1 g0 x₁ - N.G1 g0 x₂) ≤ ∑ ip, τ x₂ ip * x₂ ip - ∑ ip, τ x₁ ip * x₁ ip ∧
      ∑ ip, τ x₂ ip * x₂ ip - ∑ ip, τ x₁ ip * x₁ ip ≤ l₂ * (N.G1 g0 x₁ - N.G1 g0 x₂)) := by
  have hpair : ∀ (l : ℝ) (y z : N.Flow),
      ∑ ip, Inst.pricedCost τ (N.single g0) (fun _ => l) y ip * z ip =
        ∑ ip, τ y ip * z ip + l * N.G1 g0 z := by
    intro l y z
    rw [pricedCost_pair, Fintype.sum_unique (fun j : Unit => l * ∑ ip, N.single g0 j y ip * z ip)]
    rfl
  have A1 := wardrop_vi _ x₁ hx₁.1 hx₁.2 x₂ hx₂.1
  have A2 := wardrop_vi _ x₂ hx₂.1 hx₂.2 x₁ hx₁.1
  rw [hpair, hpair] at A1 A2
  have e1 : ∑ ip, τ x₁ ip * (x₂ ip - x₁ ip) = ∑ ip, τ x₁ ip * x₂ ip - ∑ ip, τ x₁ ip * x₁ ip :=
    sum_sub_mul _ _ _
  have e2 : ∑ ip, τ x₂ ip * (x₂ ip - x₁ ip) = ∑ ip, τ x₂ ip * x₂ ip - ∑ ip, τ x₂ ip * x₁ ip :=
    sum_sub_mul _ _ _
  have hm := hmon x₂ hx₂.1 x₁ hx₁.1
  have e3 : ∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip) =
      ∑ ip, τ x₂ ip * (x₂ ip - x₁ ip) - ∑ ip, τ x₁ ip * (x₂ ip - x₁ ip) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hchain : l₁ * (N.G1 g0 x₁ - N.G1 g0 x₂) ≤ ∑ ip, τ x₁ ip * (x₂ ip - x₁ ip) ∧
      ∑ ip, τ x₁ ip * (x₂ ip - x₁ ip) ≤ ∑ ip, τ x₂ ip * (x₂ ip - x₁ ip) ∧
      ∑ ip, τ x₂ ip * (x₂ ip - x₁ ip) ≤ l₂ * (N.G1 g0 x₁ - N.G1 g0 x₂) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]; nlinarith
    · linarith
    · rw [e2]; nlinarith
  refine ⟨hchain, fun hconst => ?_⟩
  have hc : τ x₁ = τ x₂ := hconst x₁ hx₁.1 x₂ hx₂.1
  have eT : ∑ ip, τ x₂ ip * x₂ ip - ∑ ip, τ x₁ ip * x₁ ip = ∑ ip, τ x₁ ip * (x₂ ip - x₁ ip) := by
    rw [e1, hc]
  rw [eT]
  refine ⟨hchain.1, ?_⟩
  have := hchain.2.2
  rw [← hc] at this
  exact this
