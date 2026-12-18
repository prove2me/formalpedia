-- Prove2me | solution 1 for CarbonPricingTraffic.claim_3_1_pareto_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:50.371859+00:00
-- url     : https://prove2.me/submissions/8dd787df-7e87-42ae-b925-ed7eb5accbcc

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] (g0 : J → N.Path → ℝ)
    (hg0 : ∀ j ip, 0 ≤ g0 j ip) (B : J → ℝ) (hB : N.ParetoMinimal (Inst.constExt g0) B) :
    (∀ x ∈ N.feasible, N.Respects (Inst.constExt g0) B x →
      ∀ j, Inst.totalExt (Inst.constExt g0) j x = B j) ∧
    (∀ u ∈ N.feasible, N.Respects (Inst.constExt g0) B u →
      {x | x ∈ N.feasible ∧ ∀ j, ∑ ip, Inst.constExt g0 j u ip * x ip ≤
          Inst.totalExt (Inst.constExt g0) j u} =
        {x | x ∈ N.feasible ∧ N.Respects (Inst.constExt g0) B x}) := by
  have tight : ∀ x ∈ N.feasible, N.Respects (Inst.constExt g0) B x →
      ∀ j, Inst.totalExt (Inst.constExt g0) j x = B j := by
    intro x hx hR
    have hfeasG : N.BudgetFeasible (Inst.constExt g0) (fun j => Inst.totalExt (Inst.constExt g0) j x) :=
      ⟨fun j => Finset.sum_nonneg fun ip _ => mul_nonneg (hg0 j ip) (hx.1 ip), x, hx,
        fun j => le_rfl⟩
    have := hB.2 _ hfeasG hR
    exact fun j => congrFun this j
  refine ⟨tight, fun u hu hRu => ?_⟩
  ext x
  simp only [Set.mem_setOf_eq]
  have hGu := tight u hu hRu
  constructor
  · rintro ⟨hx, hc⟩
    refine ⟨hx, fun j => ?_⟩
    have := hc j
    rw [hGu j] at this
    exact this
  · rintro ⟨hx, hR⟩
    refine ⟨hx, fun j => ?_⟩
    rw [hGu j]
    exact hR j
