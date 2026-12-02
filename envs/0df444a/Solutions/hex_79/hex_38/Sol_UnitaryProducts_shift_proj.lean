-- Prove2me | solution 1 for UnitaryProducts.shift_proj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:15:01.136364+00:00
-- url     : https://prove2.me/submissions/49b96e39-3438-427c-9575-e9f4b03766ab

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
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
theorem _root_.solution {m : ℝ} (hT : IsDiag b ev T) (S : Set ℝ) (x : (EuclideanSpace ℂ (Fin d))) :
    (T - (m : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))) (proj b ev S x)
      = proj b ev S ((T - (m : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))) x) := by
  refine ext_basis b fun j ↦ ?_
  rw [inner_shift b ev hT, inner_proj, inner_proj, inner_shift b ev hT]
  by_cases h : ev j ∈ S <;> simp [h]
end UnitaryProducts
