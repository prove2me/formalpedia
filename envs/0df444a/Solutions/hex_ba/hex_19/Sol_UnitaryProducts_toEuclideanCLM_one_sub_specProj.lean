-- Prove2me | solution 1 for UnitaryProducts.toEuclideanCLM_one_sub_specProj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:13:41.476434+00:00
-- url     : https://prove2.me/submissions/825e8e66-1d63-4da3-90c5-f020a905d2d4

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Theorems.hex_c2.hex_cb.Thm_UnitaryProducts_proj_add_compl
public import Theorems.hex_ce.hex_28.Thm_UnitaryProducts_toEuclideanCLM_specProj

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
    𝒯 (1 - specProj hA S) = proj hA.eigenvectorBasis hA.eigenvalues Sᶜ := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [map_sub, map_one, ContinuousLinearMap.sub_apply, toEuclideanCLM_specProj]
  have h := proj_add_compl hA.eigenvectorBasis hA.eigenvalues S x
  simp only [ContinuousLinearMap.one_apply]
  linear_combination (norm := module) -h
end UnitaryProducts
