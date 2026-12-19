-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_intertemporal_banking_vi
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:41:19.329486+00:00
-- url     : https://prove2.me/submissions/05d701cc-25e2-4d60-bde4-b2c12f2af4e7

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution {S : Type} [Fintype S] (N : S → Inst)
    (τ : ∀ s, (N s).Flow → (N s).Flow) (g0 : ∀ s, (N s).Path → ℝ) (B t : ℝ) (ht : 0 ≤ t)
    (x : ∀ s, (N s).Flow) (hx : ∀ s, x s ∈ (N s).WE1 (τ s) (g0 s) t)
    (hB : ∑ s, (N s).G1 (g0 s) (x s) ≤ B) (hcs : t * (B - ∑ s, (N s).G1 (g0 s) (x s)) = 0)
    (y : ∀ s, (N s).Flow) (hy : ∀ s, y s ∈ (N s).feasible) (hyB : ∑ s, (N s).G1 (g0 s) (y s) ≤ B) :
    0 ≤ ∑ s, ∑ ip, τ s (x s) ip * (y s ip - x s ip) ∧
    ((∀ s, ∀ u ∈ (N s).feasible, ∀ v ∈ (N s).feasible,
        0 ≤ ∑ ip, (τ s u ip - τ s v ip) * (u ip - v ip)) →
      0 ≤ ∑ s, ∑ ip, τ s (y s) ip * (y s ip - x s ip)) := by
  -- Wardrop variational inequality for the priced cost in a single period
  have wvi : ∀ (M : Inst) (c : M.Flow) (u w : M.Flow), u ∈ M.feasible → w ∈ M.feasible →
      (∀ (i : M.I) (p q : M.P i), 0 < u ⟨i, p⟩ → c ⟨i, p⟩ ≤ c ⟨i, q⟩) →
      0 ≤ ∑ ip, c ip * (w ip - u ip) := by
    intro M c u w hu hw hW
    rw [Fintype.sum_sigma]
    refine Finset.sum_nonneg fun i _ => ?_
    set m := Finset.univ.inf' Finset.univ_nonempty (fun q : M.P i => c ⟨i, q⟩)
    have hm : ∀ q, m ≤ c ⟨i, q⟩ := fun q => Finset.inf'_le _ (Finset.mem_univ q)
    have hu' : ∑ q : M.P i, c ⟨i, q⟩ * u ⟨i, q⟩ = ∑ q : M.P i, m * u ⟨i, q⟩ := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rcases (hu.1 ⟨i, q⟩).lt_or_eq with hpos | hz
      · have : c ⟨i, q⟩ ≤ m := Finset.le_inf' _ _ fun r _ => hW i q r hpos
        rw [le_antisymm this (hm q)]
      · rw [← hz]; ring
    have hw' : ∑ q : M.P i, m * w ⟨i, q⟩ ≤ ∑ q : M.P i, c ⟨i, q⟩ * w ⟨i, q⟩ :=
      Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (hm q) (hw.1 ⟨i, q⟩)
    have hd : ∑ q : M.P i, m * u ⟨i, q⟩ = ∑ q : M.P i, m * w ⟨i, q⟩ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, hu.2 i, hw.2 i]
    have e : ∑ q : M.P i, c ⟨i, q⟩ * (w ⟨i, q⟩ - u ⟨i, q⟩) =
        ∑ q : M.P i, c ⟨i, q⟩ * w ⟨i, q⟩ - ∑ q : M.P i, c ⟨i, q⟩ * u ⟨i, q⟩ := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    show 0 ≤ ∑ q : M.P i, c ⟨i, q⟩ * (w ⟨i, q⟩ - u ⟨i, q⟩)
    rw [e, hu', hd]; linarith
  have per : ∀ s, t * ((N s).G1 (g0 s) (x s) - (N s).G1 (g0 s) (y s)) ≤
      ∑ ip, τ s (x s) ip * (y s ip - x s ip) := by
    intro s
    have hc : ∀ ip, Inst.pricedCost (τ s) ((N s).single (g0 s)) (fun _ => t) (x s) ip =
        τ s (x s) ip + t * g0 s ip := by
      intro ip; simp [Inst.pricedCost, Inst.single]
    have h := wvi (N s) (fun ip => τ s (x s) ip + t * g0 s ip) (x s) (y s) (hx s).1 (hy s)
      (fun i p q hp => by have := (hx s).2 i p q hp; rwa [hc, hc] at this)
    have e : ∑ ip, (τ s (x s) ip + t * g0 s ip) * (y s ip - x s ip) =
        ∑ ip, τ s (x s) ip * (y s ip - x s ip) +
          t * ((N s).G1 (g0 s) (y s) - (N s).G1 (g0 s) (x s)) := by
      simp only [Inst.G1]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ip _ => by ring
    rw [e] at h
    linarith
  have part1 : 0 ≤ ∑ s, ∑ ip, τ s (x s) ip * (y s ip - x s ip) := by
    have hs := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => per s
    rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hs
    have h1 : t * ∑ s, (N s).G1 (g0 s) (y s) ≤ t * B := mul_le_mul_of_nonneg_left hyB ht
    nlinarith
  refine ⟨part1, fun hmon => ?_⟩
  have hs : ∀ s, ∑ ip, τ s (x s) ip * (y s ip - x s ip) ≤
      ∑ ip, τ s (y s) ip * (y s ip - x s ip) := by
    intro s
    have h := hmon s (y s) (hy s) (x s) (hx s).1
    rw [← sub_nonneg, ← Finset.sum_sub_distrib]
    refine h.trans_eq (Finset.sum_congr rfl fun ip _ => by ring)
  exact part1.trans (Finset.sum_le_sum fun s _ => hs s)
