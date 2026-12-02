-- Prove2me | solution 1 for KKPSpectral.BN.isHermitian_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:58:33.822943+00:00
-- url     : https://prove2.me/submissions/94acfcc3-060b-45b7-a08c-f771db733988

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Definitions.hex_b8.hex_d1.Def_KKPSpectral_BN_Spectral_Variational
public import Theorems.hex_90.hex_39.Thm_KKPSpectral_BN_vecMulVec_mulVec_real
public import Theorems.hex_79.hex_78.Thm_KKPSpectral_BN_isHermitian_eq_sum_smul_vecMulVec
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
attribute [local simp] KKPSpectral.BN.posPart_apply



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
theorem _root_.solution (hB : B.IsHermitian) (x : n → ℝ) :
    x ⬝ᵥ B *ᵥ x =
      ∑ k, hB.eigenvalues k *
        ((hB.eigenvectorBasis k : n → ℝ) ⬝ᵥ x) ^ 2 := by
  have hx :
      B = ∑ k, hB.eigenvalues k •
        vecMulVec (hB.eigenvectorBasis k : n → ℝ)
          (hB.eigenvectorBasis k : n → ℝ) := by
    simpa [IsHermitian.eigenvectorUnitary_col_eq] using
      isHermitian_eq_sum_smul_vecMulVec hB
  conv_lhs => rw [hx]
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_mulVec, dotProduct_smul, vecMulVec_mulVec_real, dotProduct_smul]
  rw [dotProduct_comm x]
  ring
end BN
