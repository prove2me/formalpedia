-- Prove2me | solution 1 for P2M_BN_dotProduct_mulVec_eq_sum_eigenvalues__0d8bd7440a52
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:11:33.592867+00:00
-- url     : https://prove2.me/submissions/75a4c32e-24ba-45b5-b4ed-9bbaa3ad99f8

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
namespace BN
theorem _root_.solution (hA : A.IsHermitian) (x : n → ℝ) :
    x ⬝ᵥ A *ᵥ x =
      ∑ i, hA.eigenvalues₀ i *
        euclInner ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
          finrank_euclideanSpace i) (toLp 2 x) ^ 2 := by
  let hT := (isSymmetric_toEuclideanLin_iff (A := A)).mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let xE : EuclideanSpace ℝ n := toLp 2 x
  have hinter : euclInner xE (A.toEuclideanLin xE) = x ⬝ᵥ A *ᵥ x := by
    simp only [euclInner, xE]
    change Inner.inner (𝕜 := ℝ) (toLp 2 x) (toLp 2 (A *ᵥ x)) = _
    rw [EuclideanSpace.inner_toLp_toLp]
    simp [dotProduct_comm]
  have hTx : A.toEuclideanLin xE =
      ∑ i, (hA.eigenvalues₀ i * Inner.inner (𝕜 := ℝ) (b i) xE) • b i := by
    conv_lhs => rw [← b.sum_repr' xE]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hT.apply_eigenvectorBasis, smul_smul, mul_comm]
    rfl
  simp only [euclInner] at hinter ⊢
  rw [← hinter, hTx, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right xE (b i), real_inner_comm xE]
  ring
end BN
