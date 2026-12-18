-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_diminishing_returns_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:23:16.168112+00:00
-- url     : https://prove2.me/submissions/3bcd2c28-4a09-4ba2-9245-c43f3205c26c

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
    (g0 : N.Path → ℝ) (t : ℝ) (ht : 0 < t) (x : N.Flow) (hx : x ∈ N.WE1 τ g0 t)
    (y : N.Flow) (hy : y ∈ N.feasible) :
    t * (N.G1 g0 x - N.G1 g0 y) ≤ ∑ ip, τ y ip * (y ip - x ip) ∧
      ∑ ip, τ y ip * (y ip - x ip) ≤
        ∑ i, N.d i * (Finset.univ.sup' Finset.univ_nonempty (fun p : N.P i => τ y ⟨i, p⟩) -
          Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => τ y ⟨i, p⟩)) ∧
      N.G1 g0 x - N.G1 g0 y ≤
        (∑ i, N.d i * (Finset.univ.sup' Finset.univ_nonempty (fun p : N.P i => τ y ⟨i, p⟩) -
          Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => τ y ⟨i, p⟩))) / t := by
  have hpair : ∀ (l : ℝ) (u z : N.Flow),
      ∑ ip, Inst.pricedCost τ (N.single g0) (fun _ => l) u ip * z ip =
        ∑ ip, τ u ip * z ip + l * N.G1 g0 z := by
    intro l u z
    rw [pricedCost_pair, Fintype.sum_unique (fun j : Unit => l * ∑ ip, N.single g0 j u ip * z ip)]
    rfl
  have A := wardrop_vi _ x hx.1 hx.2 y hy
  rw [hpair, hpair] at A
  have hm := hmon y hy x hx.1
  have e1 : ∑ ip, τ x ip * (y ip - x ip) = ∑ ip, τ x ip * y ip - ∑ ip, τ x ip * x ip :=
    sum_sub_mul _ _ _
  have e3 : ∑ ip, (τ y ip - τ x ip) * (y ip - x ip) =
      ∑ ip, τ y ip * (y ip - x ip) - ∑ ip, τ x ip * (y ip - x ip) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 : t * (N.G1 g0 x - N.G1 g0 y) ≤ ∑ ip, τ y ip * (y ip - x ip) := by
    have : t * (N.G1 g0 x - N.G1 g0 y) ≤ ∑ ip, τ x ip * (y ip - x ip) := by rw [e1]; linarith
    linarith
  set M : N.I → ℝ := fun i => Finset.univ.sup' Finset.univ_nonempty (fun p : N.P i => τ y ⟨i, p⟩)
    with hM
  set m : N.I → ℝ := fun i => Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => τ y ⟨i, p⟩)
    with hm'
  have hup : ∑ ip, τ y ip * y ip ≤ ∑ i, N.d i * M i := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← hy.2 i, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [mul_comm (y ⟨i, p⟩)]
    exact mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fun p : N.P i => τ y ⟨i, p⟩) (Finset.mem_univ p)) (hy.1 ⟨i, p⟩)
  have hlow : ∑ i, N.d i * m i ≤ ∑ ip, τ y ip * x ip := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← hx.1.2 i, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [mul_comm (x ⟨i, p⟩)]
    exact mul_le_mul_of_nonneg_right
      (Finset.inf'_le (fun p : N.P i => τ y ⟨i, p⟩) (Finset.mem_univ p)) (hx.1.1 ⟨i, p⟩)
  have h2 : ∑ ip, τ y ip * (y ip - x ip) ≤ ∑ i, N.d i * (M i - m i) := by
    rw [sum_sub_mul]
    have : ∑ i, N.d i * (M i - m i) = ∑ i, N.d i * M i - ∑ i, N.d i * m i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; linarith
  refine ⟨h1, h2, ?_⟩
  rw [le_div_iff₀ ht]
  linarith
