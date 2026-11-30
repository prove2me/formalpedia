-- Prove2me | solution 1 for SYK.density_variance_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:04:00.637435+00:00
-- url     : https://prove2.me/submissions/a09e3302-0414-4aa6-b127-7f4a1c371f8c

module
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Theorems.hex_35.hex_75.Thm_SYK_expectation_star_eq
public import Theorems.hex_a7.hex_1f.Thm_SYK_expectation_im_eq_zero

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open SYK
variable {d : Type*} [Fintype d] [DecidableEq d]
omit [DecidableEq d]
namespace SYK
theorem _root_.solution
    {ρ B : Matrix d d ℂ} (hρ : IsDensityMatrix ρ) (hB : star B = B) :
    0 ≤ (expectation ρ (B * B)).re - (expectation ρ B).re ^ 2 := by
  classical
  let z : ℂ := expectation ρ B
  let C : Matrix d d ℂ := B - z • (1 : Matrix d d ℂ)
  have hzstar : star z = z := by
    exact expectation_star_eq hρ hB
  have hC : star C = C := by
    simp [C, hB, hzstar]
  have hpos := hρ.1.conjTranspose_mul_mul_same C
  have htrace : 0 ≤ (Matrix.trace (star C * ρ * C)).re := by
    have hz : 0 ≤ Matrix.trace (Matrix.conjTranspose C * ρ * C) :=
      hpos.trace_nonneg
    exact (RCLike.nonneg_iff.mp hz).1
  have hcycle : Matrix.trace (star C * ρ * C) =
      Matrix.trace (ρ * (C * C)) := by
    rw [hC, Matrix.trace_mul_cycle C ρ C,
      Matrix.trace_mul_comm (C * C) ρ]
  have hCC : C * C =
      B * B - (2 * z) • B + z ^ 2 • 1 := by
    simp only [C, sub_mul, mul_sub]
    simp only [Algebra.smul_mul_assoc, one_mul,
      Algebra.mul_smul_comm, mul_one]
    rw [show (2 : ℂ) * z = z + z by ring, add_smul]
    simp only [smul_smul, pow_two]
    abel
  rw [hcycle, hCC] at htrace
  have htraceρ : Matrix.trace ρ = (1 : ℂ) := hρ.2
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    Matrix.mul_one, smul_eq_mul] at htrace
  have htrace' : 0 ≤
      (expectation ρ (B * B) - (2 * z) * expectation ρ B +
        z ^ 2 * Matrix.trace ρ).re := by
    simpa [expectation] using htrace
  rw [show expectation ρ B = z from rfl, htraceρ] at htrace'
  have hzim : z.im = 0 := by
    exact expectation_im_eq_zero hρ hB
  dsimp [z] at htrace' hzim ⊢
  norm_num [Complex.mul_re, pow_two] at htrace'
  nlinarith
end SYK
