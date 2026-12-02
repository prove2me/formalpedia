-- Prove2me | solution 1 for UnitaryProducts.inner_basis_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:10:47.192734+00:00
-- url     : https://prove2.me/submissions/f8a9ea2c-2751-46d0-9385-23d132649ce0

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
theorem _root_.solution (s : Finset (Fin d)) (l : Fin d → ℂ) (j : Fin d) :
    ⟪b j, ∑ i ∈ s, l i • b i⟫_ℂ = if j ∈ s then l j else 0 := by
  simp only [inner_sum, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  simp [Finset.sum_ite_eq]
end UnitaryProducts
