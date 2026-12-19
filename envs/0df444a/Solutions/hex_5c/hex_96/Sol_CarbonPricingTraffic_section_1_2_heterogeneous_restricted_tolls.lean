-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_heterogeneous_restricted_tolls
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:46:07.602525+00:00
-- url     : https://prove2.me/submissions/7af35568-68de-428c-aefb-505e0145f54f

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_2c.hex_a2.Thm_CarbonPricingTraffic_section_1_2_heterogeneous_tolls_characterization

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    [DecidableEq E] (T : Finset E) (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)]
    (α : N.I → ℝ) (hα : ∀ i, 0 < α i) (τ : N.Flow → N.Flow) (u : N.Flow) (hu : u ∈ N.feasible) :
    (∃ θ : E → ℝ, (∀ e, 0 ≤ θ e) ∧ (∀ e, e ∉ T → θ e = 0) ∧
      N.IsWardrop (fun x ip => τ x ip + α ip.1 * ∑ e ∈ Finset.univ.filter (uses ip), θ e) u) ↔
    ∀ x ∈ N.feasible,
      (∀ e ∈ T, ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip ≤
        ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), u ip) →
      ∑ ip, τ u ip / α ip.1 * u ip ≤ ∑ ip, τ u ip / α ip.1 * x ip := by
  classical
  have R := section_1_2_heterogeneous_tolls_characterization N (E := {e // e ∈ T})
    (fun ip e => uses ip e.1) α hα τ u hu
  -- sum over the tollable edges = sum over all edges for a toll supported on `T`
  have key : ∀ (θ : E → ℝ), (∀ e, e ∉ T → θ e = 0) → ∀ ip : N.Path,
      ∑ e ∈ Finset.univ.filter (uses ip), θ e =
        ∑ e ∈ Finset.univ.filter (fun e : {e // e ∈ T} => uses ip e.1), θ e.1 := by
    intro θ hθ ip
    rw [Finset.sum_filter, Finset.sum_filter]
    rw [Finset.sum_coe_sort T (fun e => if uses ip e then θ e else 0)]
    symm
    apply Finset.sum_subset (Finset.subset_univ T)
    intro e _ he
    simp [hθ e he]
  refine Iff.trans ?_ (R.trans ⟨fun h x hx hle => h x hx fun e => hle e.1 e.2,
    fun h x hx hle => h x hx fun e he => hle ⟨e, he⟩⟩)
  constructor
  · rintro ⟨θ, hθ0, hθT, hW⟩
    refine ⟨fun e => θ e.1, fun e => hθ0 e.1, ?_⟩
    have : (fun x ip => τ x ip + α ip.1 * ∑ e ∈ Finset.univ.filter (uses ip), θ e) =
        (fun x ip => τ x ip + α ip.1 *
          ∑ e ∈ Finset.univ.filter (fun e : {e // e ∈ T} => uses ip e.1), θ e.1) := by
      funext x ip; rw [key θ hθT ip]
    rw [← this]; exact hW
  · rintro ⟨θ', hθ'0, hW⟩
    let θ : E → ℝ := fun e => if h : e ∈ T then θ' ⟨e, h⟩ else 0
    have hθT : ∀ e, e ∉ T → θ e = 0 := fun e he => by simp [θ, he]
    refine ⟨θ, fun e => by by_cases h : e ∈ T <;> simp [θ, h, hθ'0], hθT, ?_⟩
    have : (fun x ip => τ x ip + α ip.1 * ∑ e ∈ Finset.univ.filter (uses ip), θ e) =
        (fun x ip => τ x ip + α ip.1 *
          ∑ e ∈ Finset.univ.filter (fun e : {e // e ∈ T} => uses ip e.1), θ' e) := by
      funext x ip; rw [key θ hθT ip]; simp [θ]
    rw [this]; exact hW
