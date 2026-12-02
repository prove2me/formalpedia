-- Prove2me | solution 1 for UnitaryProducts.isStarProjection_specProj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:14:21.171762+00:00
-- url     : https://prove2.me/submissions/9fb2c1f0-aebb-491f-a95c-72a9b02bfe31

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Theorems.hex_2c.hex_e9.Thm_UnitaryProducts_proj_proj
public import Theorems.hex_21.hex_4c.Thm_UnitaryProducts_adjoint_proj
public import Theorems.hex_ce.hex_28.Thm_UnitaryProducts_toEuclideanCLM_specProj
public import Theorems.hex_53.hex_71.Thm_UnitaryProducts_toEuclideanCLM_injective


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
open Classical
namespace UnitaryProducts
theorem _root_.solution {A : 𝕄} (hA : A.IsHermitian) (S : Set ℝ) :
    IsStarProjection (specProj hA S) where
  isIdempotentElem := toEuclideanCLM_injective fun v ↦ by
    rw [map_mul, ContinuousLinearMap.mul_apply, toEuclideanCLM_specProj, proj_proj]
  isSelfAdjoint := toEuclideanCLM_injective fun v ↦ by
    rw [map_star, toEuclideanCLM_specProj, ContinuousLinearMap.star_eq_adjoint, adjoint_proj]
end UnitaryProducts
