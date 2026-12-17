-- Prove2me | solution 1 for GlobalTheory.swap_odd_dvd
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T09:39:52.41695+00:00
-- url     : https://prove2.me/submissions/6001535e-7728-458e-83bf-b430ac5533b5

import Mathlib

open AlgebraicGeometry CategoryTheory MvPolynomial NumberField

theorem solution : ∀ {σ : Type} [DecidableEq σ] (a b : σ), a ≠ b → ∀ P : MvPolynomial σ ℝ,
    rename (Equiv.swap a b) P = -P → (X b - X a : MvPolynomial σ ℝ) ∣ P := by
  intro σ _ a b hab P hP
  set φ : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ := aeval (fun i => if i = a then X b else X i) with hφ
  have hφs : φ.comp (rename (Equiv.swap a b)) = φ := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [hφ, AlgHom.comp_apply, rename_X, aeval_X, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  have hQ : φ P = 0 := by
    have h1 : φ (rename (Equiv.swap a b) P) = φ P := by rw [← AlgHom.comp_apply, hφs]
    rw [hP, map_neg] at h1
    have h2 : (2 : ℝ) • φ P = 0 := by rw [two_smul]; nth_rewrite 1 [← h1]; simp
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  let I := Ideal.span {(X b - X a : MvPolynomial σ ℝ)}
  have hmk : (Ideal.Quotient.mkₐ ℝ I).comp φ = Ideal.Quotient.mkₐ ℝ I := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, hφ, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
    split_ifs with h
    · subst h; rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]; exact Ideal.subset_span rfl
    · rfl
  have hmem : P - φ P ∈ I := by
    rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    have := congrArg (fun g => g P) hmk
    simpa [Ideal.Quotient.mkₐ_eq_mk] using this.symm
  rw [hQ, sub_zero] at hmem
  exact Ideal.mem_span_singleton.mp hmem
