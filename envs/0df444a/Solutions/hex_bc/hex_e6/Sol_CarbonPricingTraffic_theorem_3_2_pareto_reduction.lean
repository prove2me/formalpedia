-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_3_2_pareto_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:12:32.46311+00:00
-- url     : https://prove2.me/submissions/47ab0af3-67eb-4579-897a-a76658b080da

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
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (g0 : J → N.Path → ℝ) (hg0 : ∀ j ip, 0 ≤ g0 j ip) :
    (∀ B : J → ℝ, N.BudgetFeasible (Inst.constExt g0) B →
      ∃ B' : J → ℝ, N.ParetoMinimal (Inst.constExt g0) B' ∧ B' ≤ B) ∧
    (∀ B B' : J → ℝ, B' ≤ B → (∀ j, 0 ≤ B j) →
      N.BudgetImplementable τ (Inst.constExt g0) B' →
      N.BudgetImplementable τ (Inst.constExt g0) B) ∧
    ((∀ B : J → ℝ, N.ParetoMinimal (Inst.constExt g0) B →
        N.BudgetImplementable τ (Inst.constExt g0) B) →
      ∀ B : J → ℝ, N.BudgetFeasible (Inst.constExt g0) B →
        N.BudgetImplementable τ (Inst.constExt g0) B) := by
  have hG : ∀ j (x : N.Flow), Inst.totalExt (Inst.constExt g0) j x = ∑ ip, g0 j ip * x ip :=
    fun j x => rfl
  have part1 : ∀ B : J → ℝ, N.BudgetFeasible (Inst.constExt g0) B →
      ∃ B' : J → ℝ, N.ParetoMinimal (Inst.constExt g0) B' ∧ B' ≤ B := by
    intro B hB
    obtain ⟨hB0, x1, hx1, hx1B⟩ := hB
    set K := {x : N.Flow | x ∈ N.feasible ∧ N.Respects (Inst.constExt g0) B x} with hK
    have hKc : IsCompact K := by
      apply (CarbonPricingTraffic.Aux.feasible_compact N).of_isClosed_subset
      · have hRc : IsClosed {x : N.Flow | N.Respects (Inst.constExt g0) B x} := by
          have e : {x : N.Flow | N.Respects (Inst.constExt g0) B x}
              = ⋂ j, {x : N.Flow | ∑ ip, g0 j ip * x ip ≤ B j} := by
            ext x; simp [Inst.Respects, hG]
          rw [e]
          exact isClosed_iInter fun j => isClosed_le
            (continuous_finsetSum _ fun ip _ => continuous_const.mul (continuous_apply ip))
            continuous_const
        exact (CarbonPricingTraffic.Aux.feasible_closed N).inter hRc
      · exact fun x hx => hx.1
    have hcont : ContinuousOn (fun x : N.Flow => ∑ j, Inst.totalExt (Inst.constExt g0) j x) K := by
      simp only [hG]
      exact (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun ip _ =>
        continuous_const.mul (continuous_apply ip)).continuousOn
    obtain ⟨x0, hx0K, hmin⟩ := hKc.exists_isMinOn ⟨x1, hx1, hx1B⟩ hcont
    set B' : J → ℝ := fun j => Inst.totalExt (Inst.constExt g0) j x0 with hB'
    have hB'0 : ∀ j, 0 ≤ B' j := fun j => by
      simp only [hB', hG]
      exact Finset.sum_nonneg fun ip _ => mul_nonneg (hg0 j ip) (hx0K.1.1 ip)
    refine ⟨B', ⟨⟨hB'0, x0, hx0K.1, fun j => le_rfl⟩, ?_⟩, fun j => hx0K.2 j⟩
    rintro B'' ⟨-, x2, hx2, hx2B⟩ hle
    have hx2K : x2 ∈ K := ⟨hx2, fun j => (hx2B j).trans ((hle j).trans (hx0K.2 j))⟩
    have hm := hmin hx2K
    simp only [Set.mem_ofPred_eq] at hm
    have hsum : ∑ j, B' j ≤ ∑ j, B'' j :=
      hm.trans (Finset.sum_le_sum fun j _ => hx2B j)
    funext j
    have := (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp
      (le_antisymm (Finset.sum_le_sum fun j _ => hle j) hsum)
    exact this j (Finset.mem_univ j)
  have part2 : ∀ B B' : J → ℝ, B' ≤ B → (∀ j, 0 ≤ B j) →
      N.BudgetImplementable τ (Inst.constExt g0) B' →
      N.BudgetImplementable τ (Inst.constExt g0) B := by
    rintro B B' hle hB0 ⟨-, x, hx, hxB⟩
    exact ⟨hB0, x, hx, fun j => (hxB j).trans (hle j)⟩
  refine ⟨part1, part2, fun h B hB => ?_⟩
  obtain ⟨B', hB'P, hle⟩ := part1 B hB
  exact part2 B B' hle hB.1 (h B' hB'P)
