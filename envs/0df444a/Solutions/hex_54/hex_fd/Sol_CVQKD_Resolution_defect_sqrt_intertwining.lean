-- Prove2me | solution 1 for CVQKD.Resolution.defect_sqrt_intertwining
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:12.979751+00:00
-- url     : https://prove2.me/submissions/f9f25676-4d68-47eb-ad0c-db25f67c33af

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Lagrange

noncomputable section

section
open Matrix Polynomial
open scoped ComplexOrder MatrixOrder
namespace CVQKD.Resolution
open CVQKD.Fock

private theorem polynomial_intertwining (X Y T : ParameterMatrix)
    (h : X * T = T * Y) (p : ℝ[X]) :
    aeval X p * T = T * aeval Y p := by
  have hp (k : ℕ) : X ^ k * T = T * Y ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_assoc, ih, ← mul_assoc X T, h]
      simp only [mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
  | monomial k r =>
    rw [aeval_monomial, aeval_monomial, mul_assoc, hp,
      ← mul_assoc, Algebra.commutes r T, mul_assoc]

/-- Finite spectral interpolation proves functional-calculus intertwining,
without an invertibility condition on the intertwiner. -/
private theorem cfc_intertwining (X Y T : ParameterMatrix)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (h : X * T = T * Y)
    (f : ℝ → ℝ) : cfc f X * T = T * cfc f Y := by
  classical
  let s : Finset ℝ := Finset.univ.image hX.eigenvalues ∪ Finset.univ.image hY.eigenvalues
  let p : ℝ[X] := Lagrange.interpolate s id f
  have heval (x : ℝ) (hx : x ∈ s) : p.eval x = f x :=
    Lagrange.eval_interpolate_at_node f (fun _ _ _ _ he => he) hx
  have hpx : cfc f X = aeval X p := by
    rw [← cfc_polynomial p X hX.isSelfAdjoint]
    apply cfc_congr
    intro x hx
    rw [hX.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (heval _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, by simp, rfl⟩))).symm
  have hpy : cfc f Y = aeval Y p := by
    rw [← cfc_polynomial p Y hY.isSelfAdjoint]
    apply cfc_congr
    intro x hx
    rw [hY.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (heval _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, by simp, rfl⟩))).symm
  rw [hpx, hpy]
  exact polynomial_intertwining X Y T h p

private theorem sqrt_intertwining (X Y T : ParameterMatrix)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (h : X * T = T * Y) :
    CFC.sqrt X * T = T * CFC.sqrt Y := by
  rw [CFC.sqrt_eq_cfc, CFC.sqrt_eq_cfc,
    cfc_nnreal_eq_real NNReal.sqrt X, cfc_nnreal_eq_real NNReal.sqrt Y]
  exact cfc_intertwining X Y T hX.isHermitian hY.isHermitian h _
end CVQKD.Resolution
end

open Matrix Polynomial
open scoped ComplexOrder MatrixOrder
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (A : ParameterMatrix)
    (hX : (1 - A * A.conjTranspose).PosSemidef)
    (hY : (1 - A.conjTranspose * A).PosSemidef) :
    CFC.sqrt (1 - A * A.conjTranspose) * A =
      A * CFC.sqrt (1 - A.conjTranspose * A) := by
  apply sqrt_intertwining _ _ _ hX hY
  simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]
