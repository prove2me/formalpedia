-- Prove2me | solution 1 for UnitaryProducts.norm_sq_shift_proj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:12:36.284834+00:00
-- url     : https://prove2.me/submissions/c20199fe-99c0-4def-8378-7c11ff9ab9e7

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Theorems.hex_91.hex_7a.Thm_UnitaryProducts_inner_basis_sum
public import Theorems.hex_0d.hex_d5.Thm_UnitaryProducts_norm_sq_basis_sum
public import Theorems.hex_da.hex_0e.Thm_UnitaryProducts_ext_basis
public import Theorems.hex_13.hex_b5.Thm_UnitaryProducts_inner_proj
public import Theorems.hex_ff.hex_55.Thm_UnitaryProducts_inner_shift

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
variable (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (ev : Fin d → ℝ)
variable {T : (EuclideanSpace ℂ (Fin d)) →L[ℂ] (EuclideanSpace ℂ (Fin d))}
open Classical
namespace UnitaryProducts
theorem _root_.solution {m : ℝ} (hT : IsDiag b ev T) (S : Set ℝ) (x : (EuclideanSpace ℂ (Fin
    d))) :
    ‖(T - (m : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))) (proj b ev S x)‖ ^ 2
      = ∑ i ∈ idx ev S, (ev i - m) ^ 2 * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
  have hexp : (T - (m : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))) (proj b ev S x)
      = ∑ i ∈ idx ev S, (((ev i - m : ℝ) : ℂ) * ⟪b i, x⟫_ℂ) • b i :=
    ext_basis b fun j ↦ by
      rw [inner_shift b ev hT, inner_proj, inner_basis_sum]; by_cases h : ev j ∈ S <;> simp [idx, h]
  rw [hexp, norm_sq_basis_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
end UnitaryProducts
