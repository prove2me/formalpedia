-- Prove2me | solution 1 for UnitaryProducts.inner_starProjection_complement_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:12:06.801277+00:00
-- url     : https://prove2.me/submissions/0658192a-4964-4aa0-8ea7-46e1f8fbfd6c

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
open Classical
namespace UnitaryProducts
theorem _root_.solution {P : 𝕄} (hP : IsStarProjection P)
    (x y : EuclideanSpace ℂ (Fin d)) :
    inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) P x)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - P) y) = 0 := by
  have hs := (hP.isSelfAdjoint.map (Matrix.toEuclideanCLM (𝕜 := ℂ))).isSymmetric
  have he : inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) P x)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - P) y) =
      inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) P
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - P) y)) := hs _ _
  rw [he]
  rw [← ContinuousLinearMap.mul_apply, ← map_mul, hP.mul_one_sub_self, _root_.map_zero,
    ContinuousLinearMap.zero_apply, inner_zero_right]
end UnitaryProducts
