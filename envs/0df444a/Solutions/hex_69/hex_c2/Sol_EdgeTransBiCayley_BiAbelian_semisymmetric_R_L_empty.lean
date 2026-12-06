-- Prove2me | solution 1 for EdgeTransBiCayley.BiAbelian.semisymmetric_R_L_empty
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:32:59.027927+00:00
-- url     : https://prove2.me/submissions/9721aa76-dddd-4de7-b461-90935574a5ec

import Mathlib
import Definitions.hex_af.hex_4e.Def_EdgeTransBiCayley_BiAbelian_Setting
open Pointwise

namespace EdgeTransBiCayley.BiAbelian

theorem rightMul_inl {H : Type*} [Group H] [DecidableEq H] (D : BiCayData H) (g h : H) :
    rightMul D g (.inl h) = .inl (h * g) := rfl

theorem rightMul_inr {H : Type*} [Group H] [DecidableEq H] (D : BiCayData H) (g h : H) :
    rightMul D g (.inr h) = .inr (h * g) := rfl

/-- An automorphism swapping one vertex across the sides makes the graph vertex-transitive. -/
theorem vt_of_cross {H : Type*} [Group H] [DecidableEq H] (D : BiCayData H)
    (ψ : D.graph ≃g D.graph) (x y : H) (hψ : ψ (.inl x) = .inr y) :
    IsVertexTransitive D.graph := by
  have hψ' : ψ⁻¹ (.inr y) = .inl x := by
    rw [← hψ]; exact ψ.symm_apply_apply _
  intro u v
  cases u with
  | inl a =>
    cases v with
    | inl b => exact ⟨rightMul D (a⁻¹ * b), Subgroup.mem_top _, by simp [rightMul_inl]⟩
    | inr b =>
      exact ⟨(rightMul D (y⁻¹ * b)) * ψ * (rightMul D (a⁻¹ * x)), Subgroup.mem_top _, by
        simp only [RelIso.mul_apply, rightMul_inl, mul_inv_cancel_left, hψ, rightMul_inr]⟩
  | inr a =>
    cases v with
    | inl b =>
      exact ⟨(rightMul D (x⁻¹ * b)) * ψ⁻¹ * (rightMul D (a⁻¹ * y)), Subgroup.mem_top _, by
        simp only [RelIso.mul_apply, rightMul_inr, mul_inv_cancel_left, hψ', rightMul_inl]⟩
    | inr b => exact ⟨rightMul D (a⁻¹ * b), Subgroup.mem_top _, by simp [rightMul_inr]⟩

theorem S_nonempty {H : Type*} [Group H] [DecidableEq H] (D : BiCayData H)
    (hconn : D.graph.Connected) : D.S.Nonempty := by
  by_contra hS
  rw [Finset.not_nonempty_iff_eq_empty] at hS
  have hr : D.graph.Reachable (.inl 1) (.inr 1) := hconn.preconnected _ _
  obtain ⟨w⟩ := hr
  have key : ∀ {u v : H ⊕ H} (w : D.graph.Walk u v), u.isLeft = v.isLeft := by
    intro u v w
    induction w with
    | nil => rfl
    | @cons a b c h p ih =>
      rw [← ih]
      cases a <;> cases b <;> simp_all [BiCayData.graph]
  simpa using key w

theorem R_L_empty_aux {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (D : BiCayData H) (hconn : D.graph.Connected)
    (hedge : IsEdgeTransitive D.graph)
    (hnotvertex : ¬ IsVertexTransitive D.graph) :
    D.R = ∅ ∧ D.L = ∅ := by
  obtain ⟨s, hs⟩ := S_nonempty D hconn
  have hcross : D.graph.Adj (.inl 1) (.inr s) := by
    change s * 1⁻¹ ∈ D.S; simpa using hs
  constructor
  · by_contra hR
    obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hR
    have hint : D.graph.Adj (.inl 1) (.inl r) := by
      change r * 1⁻¹ ∈ D.R; simpa using hr
    obtain ⟨φ, -, hφ⟩ := hedge s(.inl 1, .inr s) hcross s(.inl 1, .inl r) hint
    simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk, Prod.mk.injEq] at hφ
    have h2 : ∃ y, φ (.inr s) = .inl y := by
      rcases hφ with ⟨h1, h⟩ | ⟨h1, h⟩ <;> exact ⟨_, h⟩
    obtain ⟨y, hy⟩ := h2
    apply hnotvertex
    refine vt_of_cross D φ.symm y s ?_
    rw [← hy]; exact φ.symm_apply_apply _
  · by_contra hL
    obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.mpr hL
    have hint : D.graph.Adj (.inr 1) (.inr l) := by
      change l * 1⁻¹ ∈ D.L; simpa using hl
    obtain ⟨φ, -, hφ⟩ := hedge s(.inl 1, .inr s) hcross s(.inr 1, .inr l) hint
    simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk, Prod.mk.injEq] at hφ
    have h2 : ∃ y, φ (.inl 1) = .inr y := by
      rcases hφ with ⟨h, h1⟩ | ⟨h, h1⟩ <;> exact ⟨_, h⟩
    obtain ⟨y, hy⟩ := h2
    exact hnotvertex (vt_of_cross D φ 1 y hy)

end EdgeTransBiCayley.BiAbelian

theorem solution {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (D : EdgeTransBiCayley.BiAbelian.BiCayData H) (hconn : D.graph.Connected)
    (hedge : EdgeTransBiCayley.BiAbelian.IsEdgeTransitive D.graph)
    (hnotvertex : ¬ EdgeTransBiCayley.BiAbelian.IsVertexTransitive D.graph) :
    D.R = ∅ ∧ D.L = ∅ :=
  EdgeTransBiCayley.BiAbelian.R_L_empty_aux D hconn hedge hnotvertex
