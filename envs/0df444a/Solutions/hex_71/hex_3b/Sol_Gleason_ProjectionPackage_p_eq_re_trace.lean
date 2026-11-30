-- Prove2me | solution 1 for Gleason.ProjectionPackage.p_eq_re_trace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:10:38.617381+00:00
-- url     : https://prove2.me/submissions/8bb699b6-6620-4dd7-bbd7-5df90bb4fe23

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Theorems.hex_22.hex_f9.Thm_Matrix_IsHermitian_eq_sum_eigenvalues_smul_rankOne
public import Theorems.hex_f6.hex_13.Thm_Gleason_eigenvalues_eq_zero_or_one
public import Theorems.hex_0c.hex_1f.Thm_Gleason_ProjectionPackage_isStarProjection_smul_rankOne
public import Theorems.hex_5e.hex_85.Thm_Gleason_ProjectionPackage_p_smul_rankOne
public import Theorems.hex_7b.hex_df.Thm_Gleason_ProjectionPackage_p_sum
public import Theorems.hex_42.hex_f7.Thm_Gleason_rankOne_mul_rankOne_of_orthonormal
public import Theorems.hex_f5.hex_31.Thm_Gleason_trace_mul_vecMulVec


set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)
namespace Gleason.ProjectionPackage
theorem _root_.solution {A : Matrix (Fin N) (Fin N) ℂ}
    (hf : ∀ v, ‖v‖ = 1 → OP.frame v = (star (⇑v) ⬝ᵥ (A *ᵥ ⇑v)).re)
    {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsStarProjection P) :
    OP.p P = ((A * P).trace).re := by
  have hPh : P.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
    exact hP.isSelfAdjoint.star_eq
  set b := hPh.eigenvectorBasis with hb
  set l := hPh.eigenvalues with hl
  have hspec : P = ∑ i, l i • rankOne (b i) := hPh.eq_sum_eigenvalues_smul_rankOne
  have hl01 : ∀ i, l i = 0 ∨ l i = 1 := eigenvalues_eq_zero_or_one hP hPh
  have hunit : ∀ i, ‖b i‖ = 1 := b.orthonormal.norm_eq_one
  have hsum : OP.p P = ∑ i, l i * OP.frame (b i) := by
    rw [hspec, OP.p_sum _ (fun i => isStarProjection_smul_rankOne (hl01 i) (hunit i))
      (fun i j hij => by
        rw [smul_mul_smul_comm, rankOne_mul_rankOne_of_orthonormal b.orthonormal hij, smul_zero])]
    exact Finset.sum_congr rfl fun i _ => OP.p_smul_rankOne (hl01 i) (b i)
  rw [hsum]
  conv_rhs => rw [hspec, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf _ (hunit i), Matrix.mul_smul, Matrix.trace_smul, rankOne, trace_mul_vecMulVec,
    Complex.real_smul, Complex.re_ofReal_mul]
end Gleason.ProjectionPackage
