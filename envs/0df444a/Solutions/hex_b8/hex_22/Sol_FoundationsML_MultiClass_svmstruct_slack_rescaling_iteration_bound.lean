-- Prove2me | solution 1 for FoundationsML.MultiClass.svmstruct_slack_rescaling_iteration_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:17:56.073823+00:00
-- url     : https://prove2.me/submissions/303bad43-a792-4485-ad71-5e2cb5e01bfb

import Mathlib

open Finset

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} [Fintype I]
    (n : ℕ) (hn : 0 < n) (C : ℝ) (hC : 0 < C) (own : I → Fin n) (v : I → E) (Δ : I → ℝ)
    (hΔ : ∀ r, 0 < Δ r) :
    let Θ : (I → ℝ) → ℝ := fun a => ∑ r, a r - 1 / 2 * ‖∑ r, a r • v r‖ ^ 2
    let DualFeas : (I → ℝ) → Prop := fun a => (∀ r, 0 ≤ a r) ∧
      ∀ i, ∑ r ∈ univ.filter (fun r => own r = i), a r / Δ r ≤ C / n
    -- (a) weak duality
    (∀ a, DualFeas a → ∀ (w : E) (ξ : Fin n → ℝ), (∀ i, 0 ≤ ξ i) →
      (∀ r, 1 - ξ (own r) / Δ r ≤ inner ℝ w (v r)) →
      Θ a ≤ 1 / 2 * ‖w‖ ^ 2 + C / n * ∑ i, ξ i) ∧
    -- (b) the dual value is at most C Δ̄
    (∀ Δbar : ℝ, 0 < Δbar → (∀ r, Δ r ≤ Δbar) → ∀ a, DualFeas a → Θ a ≤ C * Δbar) ∧
    -- (c) the iteration bound of Theorem 18 for SVM^{Δs}_1
    (∀ (Δbar Rbar ε : ℝ), 0 < Δbar → (∀ r, Δ r ≤ Δbar) → 0 < Rbar → 0 < ε →
      ∀ (t : ℕ) (α : ℕ → I → ℝ), (∀ k ≤ t, DualFeas (α k)) → 0 ≤ Θ (α 0) →
      (∀ k < t, Θ (α k) + min (C * ε / (2 * n)) (ε ^ 2 / (8 * Δbar ^ 2 * Rbar ^ 2)) ≤
        Θ (α (k + 1))) →
      (t : ℝ) ≤ max (2 * n * Δbar / ε) (8 * C * Δbar ^ 3 * Rbar ^ 2 / ε ^ 2)) := by
  intro Θ DualFeas
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have weak : ∀ a, DualFeas a → ∀ (w : E) (ξ : Fin n → ℝ), (∀ i, 0 ≤ ξ i) →
      (∀ r, 1 - ξ (own r) / Δ r ≤ inner ℝ w (v r)) →
      Θ a ≤ 1 / 2 * ‖w‖ ^ 2 + C / n * ∑ i, ξ i := by
    rintro a ⟨ha0, haC⟩ w ξ hξ hw
    set u := ∑ r, a r • v r with hu
    have h1 : ∑ r, a r ≤ inner ℝ w u + ∑ r, a r * (ξ (own r) / Δ r) := by
      rw [hu, inner_sum, ← sum_add_distrib]
      refine sum_le_sum fun r _ => ?_
      rw [real_inner_smul_right]
      have := mul_le_mul_of_nonneg_left (hw r) (ha0 r)
      nlinarith
    have h2 : ∑ r, a r * (ξ (own r) / Δ r) ≤ C / n * ∑ i, ξ i := by
      rw [← sum_fiberwise univ own, mul_sum]
      refine sum_le_sum fun i _ => ?_
      have e : ∀ r ∈ univ.filter (fun r => own r = i), a r * (ξ (own r) / Δ r) = ξ i * (a r / Δ r) := by
        intro r hr; rw [(mem_filter.1 hr).2]; ring
      rw [sum_congr rfl e, ← mul_sum, mul_comm]
      exact mul_le_mul_of_nonneg_right (haC i) (hξ i)
    have h3 : inner ℝ w u - 1 / 2 * ‖u‖ ^ 2 ≤ 1 / 2 * ‖w‖ ^ 2 := by
      have := norm_sub_sq_real w u
      nlinarith [sq_nonneg ‖w - u‖]
    show ∑ r, a r - 1 / 2 * ‖u‖ ^ 2 ≤ _
    linarith
  have bound : ∀ Δbar : ℝ, 0 < Δbar → (∀ r, Δ r ≤ Δbar) → ∀ a, DualFeas a → Θ a ≤ C * Δbar := by
    intro Δbar hpos hΔbar a ha
    have := weak a ha 0 (fun _ => Δbar) (fun _ => hpos.le) (fun r => by
      simp only [inner_zero_left]
      rw [sub_nonpos, le_div_iff₀ (hΔ r), one_mul]; exact hΔbar r)
    have e : C / n * ∑ _i : Fin n, Δbar = C * Δbar := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    rw [e, norm_zero] at this; simpa using this
  refine ⟨weak, bound, ?_⟩
  intro Δbar Rbar ε hΔb hΔbar hR hε t α hfeas h0 hstep
  set A := C * ε / (2 * n) with hA
  set B := ε ^ 2 / (8 * Δbar ^ 2 * Rbar ^ 2) with hB
  have hApos : 0 < A := by positivity
  have hBpos : 0 < B := by positivity
  have hind : ∀ k ≤ t, Θ (α 0) + k * min A B ≤ Θ (α k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have := hstep k (by omega)
      push_cast; linarith
  have htop := (hind t le_rfl).trans (bound Δbar hΔb hΔbar (α t) (hfeas t le_rfl))
  have ht : (t : ℝ) * min A B ≤ C * Δbar := by linarith
  rcases le_total A B with h | h
  · rw [min_eq_left h] at ht
    have : (t : ℝ) ≤ 2 * n * Δbar / ε := by
      rw [le_div_iff₀ hε]
      have : (t : ℝ) * A * (2 * n) ≤ C * Δbar * (2 * n) := by gcongr
      rw [hA] at this
      have e : (t : ℝ) * (C * ε / (2 * n)) * (2 * n) = C * ((t : ℝ) * ε) := by field_simp
      rw [e] at this
      nlinarith
    exact this.trans (le_max_left _ _)
  · rw [min_eq_right h] at ht
    have : (t : ℝ) ≤ 8 * C * Δbar ^ 3 * Rbar ^ 2 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : (t : ℝ) * B * (8 * Δbar ^ 2 * Rbar ^ 2) ≤ C * Δbar * (8 * Δbar ^ 2 * Rbar ^ 2) := by
        gcongr
      rw [hB] at this
      have e : (t : ℝ) * (ε ^ 2 / (8 * Δbar ^ 2 * Rbar ^ 2)) * (8 * Δbar ^ 2 * Rbar ^ 2) =
          (t : ℝ) * ε ^ 2 := by field_simp
      rw [e] at this
      linarith
    exact this.trans (le_max_right _ _)
