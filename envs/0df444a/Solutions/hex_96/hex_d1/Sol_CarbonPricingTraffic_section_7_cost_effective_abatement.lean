-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_cost_effective_abatement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:42:01.53562+00:00
-- url     : https://prove2.me/submissions/dd4d17d1-2392-44e3-bf6b-861f3c63baae

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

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
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (α β : ℝ)
    (hs : IsSmooth N τ α β) (g0 : N.Path → ℝ) (t : ℝ) (x : N.Flow) (hx : x ∈ N.WE1 τ g0 t)
    (y : N.Flow) (hy : y ∈ N.feasible) :
    (1 - β) * ∑ ip, τ x ip * x ip ≤ α * ∑ ip, τ y ip * y ip + t * (N.G1 g0 y - N.G1 g0 x) ∧
      (0 ≤ t → N.G1 g0 y ≤ N.G1 g0 x → ∑ ip, τ x ip * x ip ≤ α / (1 - β) * ∑ ip, τ y ip * y ip) := by
  obtain ⟨hα0, hβ0, hβ1, hnn, hsm⟩ := hs
  have hpair : ∀ (l : ℝ) (y z : N.Flow),
      ∑ ip, Inst.pricedCost τ (N.single g0) (fun _ => l) y ip * z ip =
        ∑ ip, τ y ip * z ip + l * N.G1 g0 z := by
    intro l y z
    rw [pricedCost_pair, Fintype.sum_unique (fun j : Unit => l * ∑ ip, N.single g0 j y ip * z ip)]
    rfl
  have A := wardrop_vi _ x hx.1 hx.2 y hy
  rw [hpair, hpair] at A
  have K := hsm x hx.1 y hy
  have h1 : (1 - β) * ∑ ip, τ x ip * x ip ≤
      α * ∑ ip, τ y ip * y ip + t * (N.G1 g0 y - N.G1 g0 x) := by nlinarith
  refine ⟨h1, fun ht hG => ?_⟩
  have h1b : 0 < 1 - β := by linarith
  have h2 : t * (N.G1 g0 y - N.G1 g0 x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (by linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ h1b]
  nlinarith
