-- Prove2me | solution 1 for SymBreakQGT.lemma_J_21
-- status  : ACCEPTED   (disprove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:55:26.066809+00:00
-- url     : https://prove2.me/submissions/1fbb8f3b-cacf-4ae6-9b5f-3d6d3cd2148b

import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic

open Matrix SymBreakQGT

theorem solution : ¬ (∀ {u v : Type} [Fintype u] [DecidableEq u] [Fintype v] {IL IR : Type}
    [Nonempty IL] [Nonempty IR] (T : Matrix v u ℂ),
    let A : lp (fun _ : IL × u × IR => ℂ) 2 → (IL × v × IR → ℂ) :=
      fun ψ x => ∑ b, T x.2.1 b * ψ (x.1, b, x.2.2)
    (∀ ψ : lp (fun _ : IL × u × IR => ℂ) 2,
      Memℓp (A ψ) 2 ∧ (∑' x, ‖A ψ x‖ ^ 2) ≤ opNormRect T ^ 2 * ‖ψ‖ ^ 2) ∧
    (∀ c : ℝ, c < opNormRect T → ∃ ψ : lp (fun _ : IL × u × IR => ℂ) 2,
      c ^ 2 * ‖ψ‖ ^ 2 < ∑' x, ‖A ψ x‖ ^ 2) ∧
    (∀ (σ : IL × u × IR ≃ IL × u × IR) (τ : IL × v × IR ≃ IL × v × IR),
      (∀ ψ : lp (fun _ : IL × u × IR => ℂ) 2,
        Memℓp (fun x => A ψ (τ x)) 2 ∧
        (∑' x, ‖A ψ (τ x)‖ ^ 2) ≤ opNormRect T ^ 2 * ∑' x, ‖ψ (σ x)‖ ^ 2) ∧
      ∀ c : ℝ, c < opNormRect T → ∃ ψ : lp (fun _ : IL × u × IR => ℂ) 2,
        c ^ 2 * ∑' x, ‖ψ (σ x)‖ ^ 2 < ∑' x, ‖A ψ (τ x)‖ ^ 2)) := by
  intro h
  have hx := @h Unit Unit _ _ _ Unit Unit _ _ 0
  have hc : -1 < opNormRect (0 : Matrix Unit Unit ℂ) :=
    lt_of_lt_of_le (by norm_num) (norm_nonneg _)
  obtain ⟨ψ, hψ⟩ := hx.2.1 (-1) hc
  simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, tsum_zero] at hψ
  exact (not_lt_of_ge (mul_nonneg (sq_nonneg _) (sq_nonneg _))) hψ
