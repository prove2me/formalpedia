-- Prove2me | solution 1 for UnitaryProducts.re_inner_I_smul_hermitian_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:03:45.668045+00:00
-- url     : https://prove2.me/submissions/94c769d6-2bb8-4c96-bdab-40de6645fee7

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {X : 𝕄} (hX : X.IsHermitian)
    (y : EuclideanSpace ℂ (Fin d)) :
    (inner ℂ y ((-I : ℂ) • (Matrix.toEuclideanCLM (𝕜 := ℂ) X y)) : ℂ).re = 0 := by
  set T := Matrix.toEuclideanCLM (𝕜 := ℂ) X with hT
  have hsa : IsSelfAdjoint T := by
    rw [IsSelfAdjoint, hT, ← map_star, show star X = X from hX.eq]
  have him : (inner ℂ y (T y) : ℂ).im = 0 := hsa.isSymmetric.im_inner_self_apply y
  rw [inner_smul_right]
  simp [Complex.mul_re, him]
end UnitaryProducts
