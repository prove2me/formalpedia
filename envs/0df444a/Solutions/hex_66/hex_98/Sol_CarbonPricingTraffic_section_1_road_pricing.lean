-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_road_pricing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:53:00.174499+00:00
-- url     : https://prove2.me/submissions/10a17495-141d-41fd-93c0-990efeffc3bd

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_87.hex_fb.Thm_CarbonPricingTraffic_theorem_3_1

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E] (uses : N.Path → E → Prop)
    [∀ ip e, Decidable (uses ip e)] (α : N.I → ℝ) (τ : N.Flow → N.Flow) (u : N.Flow)
    (hu : u ∈ N.feasible) :
    (∃ θ : E → ℝ, (∀ e, 0 ≤ θ e) ∧
      N.IsWardrop (fun x ip => τ x ip + α ip.1 * ∑ e ∈ Finset.univ.filter (uses ip), θ e) u) ↔
    ∀ x ∈ N.feasible,
      (∀ e, ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), α ip.1 * x ip ≤
        ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), α ip.1 * u ip) →
      ∑ ip, τ u ip * u ip ≤ ∑ ip, τ u ip * x ip := by
  classical
  set g : E → N.Flow → N.Flow := fun e _ ip => if uses ip e then α ip.1 else 0 with hg
  have hcost : ∀ θ : E → ℝ, Inst.pricedCost τ g θ =
      fun x ip => τ x ip + α ip.1 * ∑ e ∈ Finset.univ.filter (uses ip), θ e := by
    intro θ
    funext x ip
    simp only [Inst.pricedCost, hg, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  have hload : ∀ (e : E) (x : N.Flow), ∑ ip, g e u ip * x ip =
      ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), α ip.1 * x ip := by
    intro e x
    simp only [hg, Finset.sum_filter, ite_mul, zero_mul]
  have T := theorem_3_1 N τ g u hu
  constructor
  · rintro ⟨θ, hθ, hW⟩
    have himpl : N.FlowImplementable τ g u := ⟨θ, hθ, by
      show N.IsWardrop (Inst.pricedCost τ g θ) u
      rw [hcost]; exact hW⟩
    obtain ⟨_, hLP⟩ := T.1 himpl
    intro x hx hle
    exact hLP x hx fun e => by
      rw [hload e x]
      have : Inst.totalExt g e u = ∑ ip, g e u ip * u ip := rfl
      rw [this, hload e u]
      exact hle e
  · intro hLP
    obtain ⟨θ, hθ, hW⟩ := T.2 ⟨hu, fun x hx hle => hLP x hx fun e => by
      have h1 := hle e
      rw [hload e x] at h1
      have : Inst.totalExt g e u = ∑ ip, g e u ip * u ip := rfl
      rw [this, hload e u] at h1
      exact h1⟩
    refine ⟨θ, hθ, ?_⟩
    have : N.IsWardrop (Inst.pricedCost τ g θ) u := hW
    rwa [hcost] at this
