-- Prove2me | solution 1 for NoStretch1PRS.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:15:36.720208+00:00
-- url     : https://prove2.me/submissions/e05b3ab2-ef96-4976-8a04-fd7f9d2d0623

import Mathlib

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (M σ : Matrix ι ι ℂ)
    (hM : M.PosSemidef) (hσ : σ.PosSemidef) (d : ℝ) (hd : 1 ≤ d) (htr : σ.trace = 1)
    (hle : (((d : ℂ))⁻¹ • (1 : Matrix ι ι ℂ) - σ).PosSemidef) (s : ℝ) (hs : 1 ≤ s) :
    (M * σ).trace.re ≤ ((hM.1.cfc fun x => x ^ s).trace.re / d) ^ (1 / s) := by
  have hd0 : 0 < d := by linarith
  set U : Matrix ι ι ℂ := (hM.1.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : Uᴴ * U = 1 := hUU
  set lam : ι → ℝ := hM.1.eigenvalues with hlam
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => hM.eigenvalues_nonneg i
  set τ : Matrix ι ι ℂ := Uᴴ * σ * U with hτ
  have hτpsd : τ.PosSemidef := hσ.conjTranspose_mul_mul_same U
  have hτle : (((d : ℂ))⁻¹ • (1 : Matrix ι ι ℂ) - τ).PosSemidef := by
    have h := hle.conjTranspose_mul_mul_same U
    have e : Uᴴ * (((d : ℂ))⁻¹ • (1 : Matrix ι ι ℂ) - σ) * U =
        ((d : ℂ))⁻¹ • (1 : Matrix ι ι ℂ) - τ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU']
    rwa [e] at h
  set p : ι → ℝ := fun i => (τ i i).re with hp
  have hp0 : ∀ i, 0 ≤ p i := fun i => (Complex.nonneg_iff.1 hτpsd.diag_nonneg).1
  have hpd : ∀ i, p i ≤ d⁻¹ := by
    intro i
    have h := (Complex.nonneg_iff.1 (hτle.diag_nonneg (i := i))).1
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.sub_re] at h
    rw [← Complex.ofReal_inv, Complex.ofReal_re] at h
    linarith
  have hpsum : ∑ i, p i = 1 := by
    have : τ.trace = 1 := by
      rw [hτ, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      have hUU2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
      rw [hUU2, Matrix.one_mul, htr]
    have h2 : (τ.trace).re = 1 := by rw [this]; rfl
    rw [← h2, Matrix.trace, Complex.re_sum]; rfl
  -- the two traces in the eigenbasis
  have hMσ : (M * σ).trace.re = ∑ i, p i * lam i := by
    have hspec : M = U * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [hM.1.spectral_theorem]
      rfl
    have : (M * σ).trace = (diagonal (fun i => ((lam i : ℝ) : ℂ)) * τ).trace := by
      conv_lhs => rw [hspec]
      rw [hτ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      exact Matrix.trace_mul_comm _ _
    rw [this, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_ofReal_mul, hp]
    ring
  have hcfc : (hM.1.cfc fun x => x ^ s).trace.re = ∑ i, lam i ^ s := by
    have : (hM.1.cfc fun x => x ^ s).trace =
        (diagonal (fun i => (((lam i) ^ s : ℝ) : ℂ))).trace := by
      have e : hM.1.cfc (fun x => x ^ s) =
          U * diagonal (fun i => (((lam i) ^ s : ℝ) : ℂ)) * Uᴴ := rfl
      rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
    rw [this, Matrix.trace_diagonal, Complex.re_sum]
    simp
  -- Jensen
  have hJ : (∑ i, p i * lam i) ^ s ≤ ∑ i, p i * lam i ^ s := by
    have := (convexOn_rpow hs).map_sum_le (t := Finset.univ) (w := p) (p := lam)
      (fun i _ => hp0 i) hpsum (fun i _ => hlam0 i)
    simpa [smul_eq_mul] using this
  have hB : ∑ i, p i * lam i ^ s ≤ (∑ i, lam i ^ s) / d := by
    rw [div_eq_inv_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hpd i) (Real.rpow_nonneg (hlam0 i) s)
  have hx0 : 0 ≤ ∑ i, p i * lam i := Finset.sum_nonneg fun i _ => mul_nonneg (hp0 i) (hlam0 i)
  rw [hMσ, hcfc, one_div]
  calc ∑ i, p i * lam i = ((∑ i, p i * lam i) ^ s) ^ s⁻¹ :=
        (Real.rpow_rpow_inv hx0 (by linarith)).symm
    _ ≤ ((∑ i, lam i ^ s) / d) ^ s⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg hx0 s) (hJ.trans hB) (by positivity)
