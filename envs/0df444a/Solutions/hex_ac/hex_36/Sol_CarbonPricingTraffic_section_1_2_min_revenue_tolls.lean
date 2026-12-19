-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_min_revenue_tolls
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:42:35.944266+00:00
-- url     : https://prove2.me/submissions/3068d500-8896-4a63-a6c6-521e6d0a2fad

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_d3.hex_bc.Def_Polyhedron
import Theorems.hex_a9.hex_98.Thm_CarbonPricingTraffic_section_1_2_toll_polyhedron
import Theorems.hex_8d.hex_d2.Thm_LinearOptimization_lp_attains_or_unbounded

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (τ : N.Flow → N.Flow)
    (u : N.Flow) (hu : u ∈ N.feasible) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hne : {θ : E → ℝ | (∀ e, 0 ≤ θ e) ∧
      N.IsWardrop (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) u}.Nonempty) :
    ∃ θs ∈ {θ : E → ℝ | (∀ e, 0 ≤ θ e) ∧
        N.IsWardrop (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) u},
      ∀ θ ∈ {θ : E → ℝ | (∀ e, 0 ≤ θ e) ∧
        N.IsWardrop (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) u},
        ∑ e, w e * θs e ≤ ∑ e, w e * θ e := by
  classical
  set T := {θ : E → ℝ | (∀ e, 0 ≤ θ e) ∧
      N.IsWardrop (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) u} with hTdef
  obtain ⟨K, hK, a, b, hset⟩ := (CarbonPricingTraffic.section_1_2_toll_polyhedron N uses).1 τ u hu
  let σ : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  let κ : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let A : Matrix (Fin (Fintype.card K)) (Fin (Fintype.card E)) ℝ :=
    fun k j => -(a (κ.symm k) (σ.symm j))
  let b' : Fin (Fintype.card K) → ℝ := fun k => -(b (κ.symm k))
  let c : Fin (Fintype.card E) → ℝ := fun j => w (σ.symm j)
  -- transport between `E → ℝ` and `Fin n → ℝ`
  have hmem : ∀ θ : E → ℝ, (fun j => θ (σ.symm j)) ∈ LinearOptimization.polyhedron A b' ↔ θ ∈ T := by
    intro θ
    have hset' : T = {θ | ∀ k, ∑ e, a k e * θ e ≤ b k} := hset
    rw [hset']
    show (∀ k, b' k ≤ (A.mulVec fun j => θ (σ.symm j)) k) ↔ ∀ k, ∑ e, a k e * θ e ≤ b k
    have hrow : ∀ k : K, (A.mulVec fun j => θ (σ.symm j)) (κ k) = -∑ e, a k e * θ e := by
      intro k
      simp only [Matrix.mulVec, dotProduct, A, Equiv.symm_apply_apply]
      rw [← Finset.sum_neg_distrib]
      exact Fintype.sum_equiv σ.symm _ _ fun j => by ring
    constructor
    · intro h k
      have := h (κ k)
      rw [hrow] at this
      simp only [b', Equiv.symm_apply_apply] at this
      linarith
    · intro h k
      obtain ⟨k', rfl⟩ := κ.surjective k
      rw [hrow]
      simp only [b', Equiv.symm_apply_apply]
      linarith [h k']
  have hobj : ∀ θ : E → ℝ, c ⬝ᵥ (fun j => θ (σ.symm j)) = ∑ e, w e * θ e := by
    intro θ
    simp only [dotProduct, c]
    exact Fintype.sum_equiv σ.symm _ _ fun j => rfl
  have hback : ∀ y : Fin (Fintype.card E) → ℝ, (fun j => (fun e => y (σ e)) (σ.symm j)) = y := by
    intro y; funext j; simp
  obtain ⟨θ0, hθ0⟩ := hne
  have hpne : (LinearOptimization.polyhedron A b').Nonempty :=
    ⟨_, (hmem θ0).2 hθ0⟩
  rcases LinearOptimization.lp_attains_or_unbounded A b' c hpne with hbot | ⟨y, hy, hyopt⟩
  · exfalso
    have h0 : (0 : EReal) ≤ LinearOptimization.lpValue c (LinearOptimization.polyhedron A b') := by
      refine le_iInf₂ fun y hy => ?_
      have hy' : (fun e => y (σ e)) ∈ T := by
        rw [← hmem, hback]; exact hy
      have hcy := hobj (fun e => y (σ e))
      rw [hback] at hcy
      rw [hcy]
      exact EReal.coe_nonneg.2 (Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (hy'.1 e))
    rw [hbot] at h0
    exact absurd h0 (by simp)
  · refine ⟨fun e => y (σ e), by rw [← hmem, hback]; exact hy, fun θ hθ => ?_⟩
    have := hyopt _ ((hmem θ).2 hθ)
    have hcy := hobj (fun e => y (σ e))
    rw [hback] at hcy
    rw [hcy, hobj] at this
    exact this
