-- Prove2me | solution 1 for UnitaryProducts.inner_proj_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:11:50.095986+00:00
-- url     : https://prove2.me/submissions/ccda35f6-e7da-4d19-8eff-2c918d9d20e8

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Theorems.hex_90.hex_a8.Thm_UnitaryProducts_proj_apply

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
theorem _root_.solution (S : Set ℝ) (x y : EuclideanSpace ℂ (Fin d)) :
    ⟪proj b ev S x, y⟫_ℂ = ⟪x, proj b ev S y⟫_ℂ := by
  rw [proj_apply, proj_apply, sum_inner, inner_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, inner_conj_symm]
  ring
end UnitaryProducts
