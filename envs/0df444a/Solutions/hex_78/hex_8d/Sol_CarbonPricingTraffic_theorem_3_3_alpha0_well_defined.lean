-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_3_3_alpha0_well_defined
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:32:47.117744+00:00
-- url     : https://prove2.me/submissions/0e3022af-7b25-4d17-a9f5-bf7e1efddb49

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic.Aux

open Inst

lemma feasible_closed (N : Inst) : IsClosed N.feasible := by
  have h1 : IsClosed {x : N.Flow | ∀ ip, 0 ≤ x ip} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ip => isClosed_le continuous_const (continuous_apply ip)
  have h2 : IsClosed {x : N.Flow | ∀ i, ∑ p : N.P i, x ⟨i, p⟩ = N.d i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (continuous_finsetSum _ fun p _ => continuous_apply _) continuous_const
  exact h1.inter h2

lemma feasible_le (N : Inst) {x : N.Flow} (hx : x ∈ N.feasible) (ip : N.Path) :
    x ip ≤ N.d ip.1 := by
  obtain ⟨i, p⟩ := ip
  rw [← hx.2 i]
  exact Finset.single_le_sum (f := fun q : N.P i => x ⟨i, q⟩) (fun q _ => hx.1 ⟨i, q⟩)
    (Finset.mem_univ p)

lemma feasible_compact (N : Inst) : IsCompact N.feasible := by
  refine (isCompact_Icc (a := (0 : N.Flow)) (b := fun ip => N.d ip.1)).of_isClosed_subset
    (feasible_closed N) fun x hx => ⟨fun ip => hx.1 ip, fun ip => feasible_le N hx ip⟩

lemma feasible_nonempty (N : Inst) : N.feasible.Nonempty := by
  classical
  let p0 : ∀ i, N.P i := fun i => Classical.arbitrary _
  refine ⟨fun ip => if ip.2 = p0 ip.1 then N.d ip.1 else 0, fun ip => ?_, fun i => ?_⟩
  · dsimp only; split_ifs
    · exact (N.d_pos _).le
    · exact le_refl _
  · simp

lemma feasible_convex (N : Inst) : Convex ℝ N.feasible := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun ip => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 ip)) (mul_nonneg hb (hy.1 ip))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2 i, hy.2 i]
    rw [← add_mul, hab, one_mul]

end CarbonPricingTraffic.Aux

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (i : N.I) (w : N.P i → ℝ) :
    (∃ x₀ ∈ N.feasible, ∃ p₀ q₀ : N.P i, 0 ≤ τ x₀ ⟨i, q₀⟩ - τ x₀ ⟨i, p₀⟩ ∧
      ∀ x ∈ N.feasible, ∀ p q : N.P i, τ x ⟨i, q⟩ - τ x ⟨i, p⟩ ≤ τ x₀ ⟨i, q₀⟩ - τ x₀ ⟨i, p₀⟩) ∧
    ∃ h : ℝ, (∃ p, w p = h) ∧ (∀ p, h ≤ w p) ∧
      ((∃ p, h < w p) → ∃ m : ℝ, 0 < m ∧ (∃ p, h < w p ∧ w p - h = m) ∧
        ∀ p, h < w p → m ≤ w p - h) := by
  classical
  refine ⟨?_, ?_⟩
  · set f : N.P i × N.P i → N.Flow → ℝ := fun pq x => τ x ⟨i, pq.2⟩ - τ x ⟨i, pq.1⟩ with hf
    have hpq : ∀ pq : N.P i × N.P i, ∃ x ∈ N.feasible, IsMaxOn (f pq) N.feasible x := by
      intro pq
      apply (CarbonPricingTraffic.Aux.feasible_compact N).exists_isMaxOn
        (CarbonPricingTraffic.Aux.feasible_nonempty N)
      exact ((continuous_apply _).comp_continuousOn hτ).sub
        ((continuous_apply _).comp_continuousOn hτ)
    choose xs hxs hmax using hpq
    obtain ⟨pq0, -, hbest⟩ := Finset.exists_max_image Finset.univ (fun pq => f pq (xs pq))
      Finset.univ_nonempty
    refine ⟨xs pq0, hxs pq0, pq0.1, pq0.2, ?_, fun x hx p q => ?_⟩
    · obtain ⟨x1, hx1⟩ := CarbonPricingTraffic.Aux.feasible_nonempty N
      let p : N.P i := Classical.arbitrary _
      have h1 : f (p, p) x1 ≤ f (p, p) (xs (p, p)) := hmax (p, p) hx1
      have h2 := hbest (p, p) (Finset.mem_univ _)
      have h0 : f (p, p) x1 = 0 := by simp [hf]
      have : f pq0 (xs pq0) = τ (xs pq0) ⟨i, pq0.2⟩ - τ (xs pq0) ⟨i, pq0.1⟩ := rfl
      linarith
    · have h1 : f (p, q) x ≤ f (p, q) (xs (p, q)) := hmax (p, q) hx
      have h2 := hbest (p, q) (Finset.mem_univ _)
      exact h1.trans h2
  · obtain ⟨p0, -, hp0⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
    refine ⟨w p0, ⟨p0, rfl⟩, fun p => hp0 p (Finset.mem_univ p), fun ⟨p1, hp1⟩ => ?_⟩
    have hne : (Finset.univ.filter fun p => w p0 < w p).Nonempty :=
      ⟨p1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩⟩
    obtain ⟨p2, hp2, hmin⟩ := Finset.exists_min_image _ (fun p => w p - w p0) hne
    have hp2' := (Finset.mem_filter.mp hp2).2
    refine ⟨w p2 - w p0, by linarith, ⟨p2, hp2', rfl⟩, fun p hp => ?_⟩
    exact hmin p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
