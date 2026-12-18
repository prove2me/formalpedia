-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_toll_polyhedron
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:10:17.593263+00:00
-- url     : https://prove2.me/submissions/19678b86-52b9-4d09-a31b-0dbc21ad3466

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_ce.hex_89.Thm_CarbonPricingTraffic_section_1_2_marginal_cost_tolls

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] :
    (∀ (τ : N.Flow → N.Flow) (u : N.Flow), u ∈ N.feasible →
      ∃ (K : Type) (_ : Fintype K) (a : K → E → ℝ) (b : K → ℝ),
        {θ : E → ℝ | (∀ e, 0 ≤ θ e) ∧
            N.IsWardrop (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) u} =
          {θ | ∀ k, ∑ e, a k e * θ e ≤ b k}) ∧
    ∀ (t t' : E → ℝ → ℝ), (∀ e z, HasDerivAt (t e) (t' e z) z) → (∀ e z, 0 ≤ z → 0 ≤ t' e z) →
      ∀ xs ∈ N.feasible,
        let load : N.Flow → E → ℝ := fun x e =>
          ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
        let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
        (∀ y ∈ N.feasible, ∑ ip, τ xs ip * xs ip ≤ ∑ ip, τ y ip * y ip) →
          (fun e => load xs e * t' e (load xs e)) ∈
            {θ : E → ℝ | (∀ e, 0 ≤ θ e) ∧
              N.IsWardrop (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) xs} := by
  classical
  refine ⟨fun τ u hu => ?_, fun t t' ht hmono xs hxs => ?_⟩
  · let K := (Σ i, N.P i × N.P i) ⊕ E
    let a : K → E → ℝ := fun k e => match k with
      | Sum.inl ⟨i, (p, q)⟩ => if 0 < u ⟨i, p⟩ then
          (if uses ⟨i, p⟩ e then (1:ℝ) else 0) - (if uses ⟨i, q⟩ e then 1 else 0) else 0
      | Sum.inr e' => if e = e' then -1 else 0
    let b : K → ℝ := fun k => match k with
      | Sum.inl ⟨i, (p, q)⟩ => if 0 < u ⟨i, p⟩ then τ u ⟨i, q⟩ - τ u ⟨i, p⟩ else 0
      | Sum.inr _ => 0
    have hpair : ∀ (θ : E → ℝ) (i : N.I) (p q : N.P i),
        ∑ e, ((if uses ⟨i, p⟩ e then (1:ℝ) else 0) - (if uses ⟨i, q⟩ e then 1 else 0)) * θ e =
          ∑ e ∈ Finset.univ.filter (uses ⟨i, p⟩), θ e - ∑ e ∈ Finset.univ.filter (uses ⟨i, q⟩), θ e := by
      intro θ i p q
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    have hnn : ∀ (θ : E → ℝ) (e' : E), ∑ e, (if e = e' then (-1:ℝ) else 0) * θ e = -θ e' := by
      intro θ e'
      simp
    refine ⟨K, inferInstance, a, b, ?_⟩
    ext θ
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hθ, -, hw⟩ k
      rcases k with ⟨i, p, q⟩ | e'
      · show ∑ e, (if 0 < u ⟨i, p⟩ then
            (if uses ⟨i, p⟩ e then (1:ℝ) else 0) - (if uses ⟨i, q⟩ e then 1 else 0) else 0) * θ e ≤
            (if 0 < u ⟨i, p⟩ then τ u ⟨i, q⟩ - τ u ⟨i, p⟩ else 0)
        split_ifs with hp
        · rw [hpair]
          have := hw i p q hp
          simp only at this
          linarith
        · simp
      · show ∑ e, (if e = e' then (-1:ℝ) else 0) * θ e ≤ 0
        rw [hnn]; linarith [hθ e']
    · intro h
      refine ⟨fun e' => ?_, hu, fun i p q hp => ?_⟩
      · have := h (Sum.inr e')
        change ∑ e, (if e = e' then (-1:ℝ) else 0) * θ e ≤ 0 at this
        rw [hnn] at this; linarith
      · have := h (Sum.inl ⟨i, (p, q)⟩)
        change ∑ e, (if 0 < u ⟨i, p⟩ then
            (if uses ⟨i, p⟩ e then (1:ℝ) else 0) - (if uses ⟨i, q⟩ e then 1 else 0) else 0) * θ e ≤
            (if 0 < u ⟨i, p⟩ then τ u ⟨i, q⟩ - τ u ⟨i, p⟩ else 0) at this
        simp only [if_pos hp] at this
        rw [hpair] at this
        show τ u ⟨i, p⟩ + _ ≤ τ u ⟨i, q⟩ + _
        linarith
  · intro load τ hopt
    have h := section_1_2_marginal_cost_tolls N uses t t' ht xs hxs hopt
    exact ⟨h.2 hmono, h.1⟩
