-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_3_1_budget_interval
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:57:15.49795+00:00
-- url     : https://prove2.me/submissions/b4b6fb60-36bd-4c31-b35c-9d23c409f99b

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
theorem solution (N : Inst) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip) :
    ∃ Bmin : ℝ, 0 ≤ Bmin ∧ (∃ x ∈ N.feasible, N.G1 g0 x = Bmin) ∧
      {B : ℝ | N.BudgetFeasible (N.single g0) (fun _ => B)} = Set.Ici Bmin ∧
      ∀ B' : ℝ, N.BudgetFeasible (N.single g0) (fun _ => B') → B' ≠ Bmin → 1 * Bmin < 1 * B' := by
  have hG : ∀ x : N.Flow, Inst.totalExt (N.single g0) () x = N.G1 g0 x := fun x => rfl
  have hcont : ContinuousOn (N.G1 g0) N.feasible :=
    (continuous_finsetSum _ fun ip _ => continuous_const.mul (continuous_apply ip)).continuousOn
  obtain ⟨x0, hx0, hmin⟩ := (CarbonPricingTraffic.Aux.feasible_compact N).exists_isMinOn
    (CarbonPricingTraffic.Aux.feasible_nonempty N) hcont
  have hB0 : 0 ≤ N.G1 g0 x0 :=
    Finset.sum_nonneg fun ip _ => mul_nonneg (hg0 ip) (hx0.1 ip)
  have hset : {B : ℝ | N.BudgetFeasible (N.single g0) (fun _ => B)} = Set.Ici (N.G1 g0 x0) := by
    ext B
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, Inst.BudgetFeasible, Inst.Respects]
    constructor
    · rintro ⟨-, x, hx, hxB⟩
      have := hxB ()
      rw [hG] at this
      exact (hmin hx).trans this
    · intro hB
      refine ⟨fun _ => hB0.trans hB, x0, hx0, fun _ => ?_⟩
      rw [hG]; exact hB
  refine ⟨N.G1 g0 x0, hB0, ⟨x0, hx0, rfl⟩, hset, fun B' hB' hne => ?_⟩
  have hmem : B' ∈ {B : ℝ | N.BudgetFeasible (N.single g0) (fun _ => B)} := hB'
  rw [hset] at hmem
  simp only [one_mul]
  exact lt_of_le_of_ne hmem (Ne.symm hne)
