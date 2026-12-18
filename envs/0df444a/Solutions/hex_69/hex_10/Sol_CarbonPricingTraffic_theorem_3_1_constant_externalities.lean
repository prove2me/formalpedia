-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_3_1_constant_externalities
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:36:17.843803+00:00
-- url     : https://prove2.me/submissions/a8e6a19f-f172-467d-85fc-28ec09afa249

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_8b.hex_42.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_iff_vi

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (g0 : J → N.Path → ℝ) (x : N.Flow) :
    N.FlowImplementable τ (Inst.constExt g0) x ↔
      (x ∈ N.feasible ∧ ∀ y ∈ N.feasible,
        (∀ j, Inst.totalExt (Inst.constExt g0) j y ≤ Inst.totalExt (Inst.constExt g0) j x) →
          ∑ ip, τ x ip * x ip ≤ ∑ ip, τ x ip * y ip) := by
  have key := section_5_3_market_equilibrium_iff_vi N τ g0
    (fun j => Inst.totalExt (Inst.constExt g0) j x) x
  constructor
  · rintro ⟨price, hp, hx⟩
    obtain ⟨hxF, -, hvi⟩ := key.1 ⟨price, hp, hx, fun j => le_rfl, fun j => by ring⟩
    exact ⟨hxF, fun y hy hyB => hvi y hy hyB⟩
  · rintro ⟨hxF, hvi⟩
    obtain ⟨price, hp, hx, -, -⟩ := key.2 ⟨hxF, fun j => le_rfl, fun y hy hyB => hvi y hy hyB⟩
    exact ⟨price, hp, hx⟩
