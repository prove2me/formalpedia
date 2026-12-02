-- Prove2me | solution 1 for UnitaryProducts.norm_proj_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:14:59.190175+00:00
-- url     : https://prove2.me/submissions/01a625d6-53f0-4c66-bd22-d2bdb00e56b9

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Theorems.hex_37.hex_8e.Thm_UnitaryProducts_norm_sq_proj_add_compl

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
theorem _root_.solution (S : Set ℝ) (x : (EuclideanSpace ℂ (Fin d))) : ‖proj b ev S x‖ ≤ ‖x‖ := by
  have := norm_sq_proj_add_compl b ev S x
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith [sq_nonneg ‖proj b ev Sᶜ x‖]
end UnitaryProducts
