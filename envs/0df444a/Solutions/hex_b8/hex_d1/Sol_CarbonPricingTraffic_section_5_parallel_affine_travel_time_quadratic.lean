-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_parallel_affine_travel_time_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:40:27.998172+00:00
-- url     : https://prove2.me/submissions/0092a858-6401-456c-83a8-6a9028a474b2

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (n : ℕ) (D : ℝ) (hD : 0 < D) :
    let N : Inst := { I := Unit, P := fun _ => Fin (n + 1), d := fun _ => D, d_pos := fun _ => hD }
    ∀ (a b g0 : N.Path → ℝ), (∀ p, 0 < a p) →
    let τ : N.Flow → N.Flow := fun x p => a p * x p + b p
    ∀ (S : Finset N.Path) (l l' : ℝ) (x x' : N.Flow),
      x ∈ N.WE1 τ g0 l → x' ∈ N.WE1 τ g0 l' →
      (∀ p, p ∈ S ↔ 0 < x p) → (∀ p, p ∈ S ↔ 0 < x' p) →
      let gbar := (∑ p ∈ S, g0 p / a p) / ∑ p ∈ S, 1 / a p
      let V := ∑ p ∈ S, (g0 p - gbar) ^ 2 / a p
      let β := ∑ p ∈ S, b p * (g0 p - gbar) / a p
      0 ≤ V ∧
      ∑ p, τ x' p * x' p = ∑ p, τ x p * x p + (l' - l) * (2 * l * V + β) + (l' - l) ^ 2 * V := by
  intro N a b g0 ha τ S l l' x x' hx hx' hS hS' gbar V β
  have hpc : ∀ (t : ℝ) (y : N.Flow) (p : N.Path),
      Inst.pricedCost τ (N.single g0) (fun _ => t) y p = a p * y p + b p + t * g0 p := by
    intro t y p
    show τ y p + ∑ _j : Unit, t * g0 p = _
    rw [Fintype.sum_unique]
  have hsumP : ∀ f : N.Path → ℝ, ∑ ip, f ip = ∑ p : Fin (n + 1), f ⟨(), p⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique]
  have hle : ∀ (t : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 t → ∀ ip jq : N.Path, 0 < y ip →
      a ip * y ip + b ip + t * g0 ip ≤ a jq * y jq + b jq + t * g0 jq := by
    rintro t y hy ⟨u, p⟩ ⟨v, q⟩ h
    cases u; cases v
    rw [← hpc, ← hpc]
    exact hy.2 () p q h
  -- flows vanish off S and sum to D on S
  have hoff : ∀ (y : N.Flow), y ∈ N.feasible → (∀ p, p ∈ S ↔ 0 < y p) → ∀ p, p ∉ S → y p = 0 := by
    intro y hy hSy p hp
    have h0 := hy.1 p
    rcases h0.lt_or_eq with h | h
    · exact absurd ((hSy p).2 h) hp
    · exact h.symm
  have hSsum : ∀ (y : N.Flow), y ∈ N.feasible → (∀ p, p ∈ S ↔ 0 < y p) → ∑ p ∈ S, y p = D := by
    intro y hy hSy
    rw [Finset.sum_subset (Finset.subset_univ S) (fun p _ hp => hoff y hy hSy p hp), hsumP]
    exact hy.2 ()
  have hSx := hSsum x hx.1 hS
  have hSx' := hSsum x' hx'.1 hS'
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · rw [h, Finset.sum_empty] at hSx; linarith
    · exact h
  obtain ⟨p0, hp0⟩ := hne
  set μ := a p0 * x p0 + b p0 + l * g0 p0 with hμ
  set μ' := a p0 * x' p0 + b p0 + l' * g0 p0 with hμ'
  have heq : ∀ p ∈ S, a p * x p + b p + l * g0 p = μ := fun p hp =>
    le_antisymm (hle l x hx p p0 ((hS p).1 hp)) (hle l x hx p0 p ((hS p0).1 hp0))
  have heq' : ∀ p ∈ S, a p * x' p + b p + l' * g0 p = μ' := fun p hp =>
    le_antisymm (hle l' x' hx' p p0 ((hS' p).1 hp)) (hle l' x' hx' p0 p ((hS' p0).1 hp0))
  have hdiff : ∀ p ∈ S, x' p - x p = ((μ' - μ) - (l' - l) * g0 p) / a p := by
    intro p hp
    rw [eq_div_iff (ha p).ne']
    linear_combination heq' p hp - heq p hp
  have hA : 0 < ∑ p ∈ S, 1 / a p :=
    Finset.sum_pos (fun p _ => by have := ha p; positivity) ⟨p0, hp0⟩
  have hgbar : gbar * ∑ p ∈ S, 1 / a p = ∑ p ∈ S, g0 p / a p := by
    show (∑ p ∈ S, g0 p / a p) / (∑ p ∈ S, 1 / a p) * ∑ p ∈ S, 1 / a p = _
    field_simp
  have hz : (μ' - μ) * ∑ p ∈ S, 1 / a p - (l' - l) * ∑ p ∈ S, g0 p / a p = 0 := by
    have e1 : ∑ p ∈ S, (x' p - x p) = 0 := by rw [Finset.sum_sub_distrib, hSx', hSx]; ring
    rw [Finset.sum_congr rfl hdiff] at e1
    rw [← e1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hδ : μ' - μ = (l' - l) * gbar := by
    have h : (μ' - μ - (l' - l) * gbar) * ∑ p ∈ S, 1 / a p = 0 := by
      linear_combination hz - (l' - l) * hgbar
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · linarith
  have hflow : ∀ p ∈ S, x' p = x p - (l' - l) * (g0 p - gbar) / a p := by
    intro p hp
    have h := hdiff p hp
    rw [hδ] at h
    have : x' p = x p + ((l' - l) * gbar - (l' - l) * g0 p) / a p := by linarith
    rw [this]; ring
  refine ⟨Finset.sum_nonneg fun p _ => by have := ha p; positivity, ?_⟩
  have hT : ∀ y : N.Flow, y ∈ N.feasible → (∀ p, p ∈ S ↔ 0 < y p) →
      ∑ p, τ y p * y p = ∑ p ∈ S, (a p * y p + b p) * y p := by
    intro y hy hSy
    rw [Finset.sum_subset (Finset.subset_univ S) (fun p _ hp => by
      show (a p * y p + b p) * y p = 0
      rw [hoff y hy hSy p hp, mul_zero])]
  rw [hT x' hx'.1 hS', hT x hx.1 hS]
  set δ := l' - l with hδdef
  -- per-road expansion, using the equilibrium equation `a x + b + l g = μ`
  have hterm : ∀ p ∈ S, (a p * x' p + b p) * x' p = (a p * x p + b p) * x p +
      (-2 * δ * μ * ((g0 p - gbar) / a p) + δ * (b p * (g0 p - gbar) / a p) +
        2 * δ * l * (g0 p * ((g0 p - gbar) / a p)) + δ ^ 2 * (a p * ((g0 p - gbar) / a p) ^ 2)) := by
    intro p hp
    have hx'p : x' p = x p - δ * ((g0 p - gbar) / a p) := by rw [hflow p hp]; ring
    rw [hx'p]
    linear_combination (-2 * δ * ((g0 p - gbar) / a p)) * heq p hp
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hw : ∑ p ∈ S, (g0 p - gbar) / a p = 0 := by
    have e : ∑ p ∈ S, (g0 p - gbar) / a p = ∑ p ∈ S, (g0 p / a p - gbar * (1 / a p)) :=
      Finset.sum_congr rfl fun p _ => by ring
    rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hgbar, sub_self]
  have hgw : ∑ p ∈ S, g0 p * ((g0 p - gbar) / a p) = V := by
    have e : ∑ p ∈ S, g0 p * ((g0 p - gbar) / a p) =
        ∑ p ∈ S, ((g0 p - gbar) ^ 2 / a p + gbar * ((g0 p - gbar) / a p)) :=
      Finset.sum_congr rfl fun p _ => by ring
    rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, hw, mul_zero, add_zero]
  have haw : ∑ p ∈ S, a p * ((g0 p - gbar) / a p) ^ 2 = V :=
    Finset.sum_congr rfl fun p _ => by have := (ha p).ne'; field_simp
  rw [hw, hgw, haw]
  show _ = _ + δ * (2 * l * V + ∑ p ∈ S, b p * (g0 p - gbar) / a p) + δ ^ 2 * V
  ring
