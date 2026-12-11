-- Prove2me | solution 1 for FuchsThesis.Helstrom.eq_3_18
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T19:57:55.421505+00:00
-- url     : https://prove2.me/submissions/b39fe6ed-deae-4b48-baa3-cd50133d7db3

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_1b.hex_3a.Def_FuchsThesis_Helstrom_gammaOp

open scoped ComplexOrder
open Matrix FuchsThesis.Helstrom
open scoped ComplexOrder MatrixOrder

theorem solution {n : Type} [Fintype n] [DecidableEq n] (π0 π1 : ℝ) (hπ0 : 0 ≤ π0)
    (hπ1 : 0 ≤ π1) (hπ : π0 + π1 = 1) (ρ0 ρ1 : Matrix n n ℂ)
    (h0 : WildeQIT.IsDensityOperator ρ0) (h1 : WildeQIT.IsDensityOperator ρ1)
    (E0 : Matrix n n ℂ) (hE0 : E0.PosSemidef) (hE0' : (1 - E0).PosSemidef) :
    ∑ j, min ((gammaOp_isHermitian (π0 := π0) (π1 := π1) h0.1.isHermitian
        h1.1.isHermitian).eigenvalues j) 0 ≤
      (Matrix.trace (gammaOp π0 π1 ρ0 ρ1 * E0)).re := by
  let hG := gammaOp_isHermitian (π0 := π0) (π1 := π1) h0.1.isHermitian h1.1.isHermitian
  let U : Matrix n n ℂ := hG.eigenvectorUnitary
  let D := diagonal fun j => (hG.eigenvalues j : ℂ)
  let P := star U * E0 * U
  have hdiag : gammaOp π0 π1 ρ0 ρ1 = U * D * star U := hG.spectral_theorem
  have htr : (gammaOp π0 π1 ρ0 ρ1 * E0).trace = (D * P).trace := by
    rw [hdiag, Matrix.mul_assoc (U * D), Matrix.mul_assoc U, trace_mul_comm U]
    simp only [P, Matrix.mul_assoc]

  have hP : P.PosSemidef := hE0.conjTranspose_mul_mul_same U
  have hP' : (1-P).PosSemidef := by
    have hh := hE0'.conjTranspose_mul_mul_same U
    change (star U * (1-E0) * U).PosSemidef at hh
    have hU : star U * U = 1 := mem_unitaryGroup_iff'.mp hG.eigenvectorUnitary.property
    simpa only [P, mul_sub, sub_mul, mul_one, hU] using hh
  rw [htr]
  change (∑ j, min (hG.eigenvalues j) 0) ≤ (∑ j, (D * P) j j).re
  rw [Complex.re_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  change min (hG.eigenvalues j) 0 ≤ ((D * P) j j).re
  simp only [D, diagonal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have ha : 0 ≤ (P j j).re := (Complex.nonneg_iff.mp (hP.diag_nonneg (i := j))).1
  have hb : (P j j).re ≤ 1 := by
    have hh := (Complex.nonneg_iff.mp (hP'.diag_nonneg (i := j))).1
    simpa only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re, sub_nonneg] using hh
  rcases le_total (hG.eigenvalues j) 0 with h | h
  · rw [min_eq_left h]
    simpa using mul_le_mul_of_nonpos_left hb h
  · rw [min_eq_right h]
    exact mul_nonneg h ha
