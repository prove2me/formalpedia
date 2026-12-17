-- Prove2me | solution 1 for FermiLindbladLearn.thresholding_71
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:11:21.84814+00:00
-- url     : https://prove2.me/submissions/63f87796-3f43-4c3e-a567-5a1e1f969118

import Mathlib
import Definitions.hex_a1.hex_66.Def_FermiLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

open FermiLindbladLearn
/-- Support recovery by thresholding, arXiv:2610.00448v1, Section 6.4, eq. (71), p. 22. For the
coefficient vector `x = (h, G)` (coordinates `v`: `h_A`, `A ∈ hIdx`, and `G_{A,B}`,
`(A,B) ∈ GIdx`) and an estimate `x̂` with uniform accuracy `γ`, write
`Ω_a = {v : |x_v| > a}`. For every threshold `λ ≥ γ`,
`Ω_{λ+γ} ⊆ {v : |x̂_v| > λ} ⊆ Ω_{λ−γ}` (71); and if every coefficient is zero or has modulus greater
than `λ + γ`, the recovered support is exact: `{v : |x̂_v| > λ} = {v : x_v ≠ 0}`. -/
theorem solution {m k : ℕ} (x xh : CoeffArray m) (γ lam : ℝ) (hγl : γ ≤ lam)
    (hacc : CoeffClose k γ xh x) :
    let coords : Finset (Lab m ⊕ (Lab m × Lab m)) :=
      (hIdx m k).map Function.Embedding.inl ∪ (GIdx m k).map Function.Embedding.inr
    let val : CoeffArray m → (Lab m ⊕ (Lab m × Lab m)) → ℂ := fun z v =>
      match v with
      | Sum.inl A => z.1 A
      | Sum.inr p => z.2 p.1 p.2
    (coords.filter (fun v => lam + γ < ‖val x v‖) ⊆ coords.filter (fun v => lam < ‖val xh v‖) ∧
      coords.filter (fun v => lam < ‖val xh v‖) ⊆ coords.filter (fun v => lam - γ < ‖val x v‖)) ∧
    ((∀ v ∈ coords, val x v = 0 ∨ lam + γ < ‖val x v‖) →
      coords.filter (fun v => lam < ‖val xh v‖) = coords.filter (fun v => val x v ≠ 0)) := by
  intro coords val
  have key : ∀ v ∈ coords, ‖val xh v - val x v‖ ≤ γ := by
    intro v hv
    simp only [coords, Finset.mem_union, Finset.mem_map, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply] at hv
    rcases hv with ⟨A, hA, rfl⟩ | ⟨p, hp, rfl⟩
    · exact hacc.1 A hA
    · exact hacc.2 p hp
  have h1 : ∀ v ∈ coords, ‖val x v‖ ≤ ‖val xh v‖ + γ := by
    intro v hv
    have hk := key v hv
    have ht := norm_sub_norm_le (val x v) (val xh v)
    rw [norm_sub_rev] at ht
    linarith
  have h2 : ∀ v ∈ coords, ‖val xh v‖ ≤ ‖val x v‖ + γ := by
    intro v hv
    have hk := key v hv
    have ht := norm_sub_norm_le (val xh v) (val x v)
    linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨hv.1, ?_⟩
    have := h1 v hv.1
    linarith [hv.2]
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨hv.1, ?_⟩
    have := h2 v hv.1
    linarith [hv.2]
  · intro hgap
    ext v
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hv, hlt⟩
      refine ⟨hv, ?_⟩
      intro h0
      have := h2 v hv
      rw [h0, norm_zero] at this
      linarith
    · rintro ⟨hv, hne⟩
      refine ⟨hv, ?_⟩
      rcases hgap v hv with h0 | hbig
      · exact absurd h0 hne
      · have := h1 v hv
        linarith
