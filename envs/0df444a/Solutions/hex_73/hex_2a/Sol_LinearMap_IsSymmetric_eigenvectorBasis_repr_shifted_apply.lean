-- Prove2me | solution 1 for LinearMap.IsSymmetric.eigenvectorBasis_repr_shifted_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:25:47.402757+00:00
-- url     : https://prove2.me/submissions/c138edc9-959b-4130-a256-ddb81b28955f

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [FiniteDimensional 𝕜 E]
variable [FiniteDimensional 𝕜 F]
open LinearMap.IsSymmetric
variable {A B : E →ₗ[𝕜] E}
namespace LinearMap.IsSymmetric
theorem _root_.solution {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (c : ℝ) (x : E) (i : Fin n) :
    (hA.eigenvectorBasis hn).repr
        ((A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) x) i =
      (((hA.eigenvalues hn i - c : ℝ) : 𝕜) *
        (hA.eigenvectorBasis hn).repr x i) := by
  simp [hA.eigenvectorBasis_apply_self_apply hn x i, sub_eq_add_neg, add_mul,
    Algebra.smul_def]
end LinearMap.IsSymmetric
