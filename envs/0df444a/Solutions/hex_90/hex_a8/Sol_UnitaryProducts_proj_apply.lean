-- Prove2me | solution 1 for UnitaryProducts.proj_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:10:34.038156+00:00
-- url     : https://prove2.me/submissions/b1000a49-769f-4ed6-bb02-f86d8a242724

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta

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
open Classical
namespace UnitaryProducts
theorem _root_.solution (S : Set ℝ) (x : (EuclideanSpace ℂ (Fin d))) :
    proj b ev S x = ∑ i ∈ idx ev S, ⟪b i, x⟫_ℂ • b i := by
  simp [proj, ContinuousLinearMap.sum_apply]
end UnitaryProducts
