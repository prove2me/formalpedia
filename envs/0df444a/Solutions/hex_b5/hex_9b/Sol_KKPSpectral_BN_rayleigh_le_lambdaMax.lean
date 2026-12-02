-- Prove2me | solution 1 for KKPSpectral.BN.rayleigh_le_lambdaMax
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:00:04.786027+00:00
-- url     : https://prove2.me/submissions/7e11a11a-de69-4dad-bf5d-552bdafe8b8e

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Definitions.hex_b8.hex_d1.Def_KKPSpectral_BN_Spectral_Variational
public import Theorems.hex_cd.hex_e2.Thm_KKPSpectral_BN_parseval_eigenvectorBasis
public import Theorems.hex_5c.hex_0b.Thm_KKPSpectral_BN_isHermitian_quadratic
public import Theorems.hex_21.hex_bb.Thm_KKPSpectral_BN_eigenvalues_le_lambdaMax

set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution [Nonempty n] (hB : B.IsHermitian) {u : n → ℝ}
    (hu : u ⬝ᵥ u = 1) :
    u ⬝ᵥ B *ᵥ u ≤ lambdaMax hB := by
  rw [isHermitian_quadratic hB]
  have hle :
      ∑ k, hB.eigenvalues k * ((hB.eigenvectorBasis k : n → ℝ) ⬝ᵥ u) ^ 2 ≤
        ∑ k, lambdaMax hB * ((hB.eigenvectorBasis k : n → ℝ) ⬝ᵥ u) ^ 2 :=
    Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (eigenvalues_le_lambdaMax hB k) (sq_nonneg _)
  refine hle.trans_eq ?_
  rw [← Finset.mul_sum, parseval_eigenvectorBasis, hu, mul_one]
end BN
