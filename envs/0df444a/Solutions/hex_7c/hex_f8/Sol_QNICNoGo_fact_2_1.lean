-- Prove2me | solution 1 for QNICNoGo.fact_2_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T21:03:51.31368+00:00
-- url     : https://prove2.me/submissions/181fd838-5768-4c0a-8422-e25b2916ca01

import Definitions.hex_1b.hex_fb.Def_QNICNoGo_Linear

set_option autoImplicit false

open scoped Matrix ComplexOrder

open Matrix Polynomial in
theorem f21_tn {a : Type} [Fintype a] [DecidableEq a] (X : Matrix a a ℂ)
    (hX : X.IsHermitian) : QNICNoGo.traceNorm X = ∑ i, |hX.eigenvalues i| := by
  unfold QNICNoGo.traceNorm
  set hY := Matrix.isHermitian_conjTranspose_mul_self X
  set U : Matrix a a ℂ := (hX.eigenvectorUnitary : Matrix a a ℂ)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hsp : X = U * diagonal (RCLike.ofReal ∘ hX.eigenvalues) * star U := by
    have := hX.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hYe : Xᴴ * X = U * (diagonal (fun i => ((hX.eigenvalues i ^ 2 : ℝ) : ℂ))) * star U := by
    rw [hX.eq]
    have hXX : X * X = (U * diagonal (RCLike.ofReal ∘ hX.eigenvalues) * star U) *
        (U * diagonal (RCLike.ofReal ∘ hX.eigenvalues) * star U) := by rw [← hsp]
    rw [hXX]
    have : diagonal (fun i => ((hX.eigenvalues i ^ 2 : ℝ) : ℂ)) =
        diagonal (RCLike.ofReal ∘ hX.eigenvalues) * diagonal (RCLike.ofReal ∘ hX.eigenvalues) := by
      rw [diagonal_mul_diagonal]; congr 1; ext i; simp [pow_two]
    rw [this]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
  have hcp : (Xᴴ * X).charpoly = ∏ i, (Polynomial.X - Polynomial.C (((hX.eigenvalues i ^ 2 : ℝ) : ℂ))) := by
    rw [hYe, charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, charpoly_diagonal]
  have hroots := hY.roots_charpoly_eq_eigenvalues
  rw [hcp, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero _))] at hroots
  simp only [Polynomial.roots_X_sub_C] at hroots
  have := congrArg (fun m : Multiset ℂ => (m.map (fun z => Real.sqrt z.re)).sum) hroots
  simp only [Multiset.map_map, Function.comp_def] at this
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  have h2 : (Finset.univ.val.bind fun i => ({((hX.eigenvalues i ^ 2 : ℝ) : ℂ)} : Multiset ℂ)) =
      Finset.univ.val.map (fun i => ((hX.eigenvalues i ^ 2 : ℝ) : ℂ)) := by
    simp [Multiset.bind_singleton]
  rw [h2, Multiset.map_map] at this
  simp only [Function.comp_def, RCLike.ofReal_re, Complex.ofReal_re, Real.sqrt_sq_eq_abs] at this
  rw [this]; congr 1

open Matrix in
theorem solution {a : Type} [Fintype a] [DecidableEq a] (X : Matrix a a ℂ)
    (hX : X.IsHermitian) :
    (QNICNoGo.posPart X hX).trace.re = (QNICNoGo.traceNorm X + X.trace.re) / 2 := by
  rw [f21_tn X hX, hX.trace_eq_sum_eigenvalues]
  unfold QNICNoGo.posPart
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re, RCLike.ofReal_re]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  have e : ∀ r : ℝ, (RCLike.ofReal r : ℂ).re = r := fun r => Complex.ofReal_re r
  apply Finset.sum_congr rfl; intro i _
  rw [e]
  rcases le_total 0 (hX.eigenvalues i) with h | h
  · rw [max_eq_left h, abs_of_nonneg h]; ring
  · rw [max_eq_right h, abs_of_nonpos h]; ring
