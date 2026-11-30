-- Prove2me | solution 1 for LinearMap.IsSymmetric.davisKahan_eigenvector_angle_of_gap_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:56:06.99486+00:00
-- url     : https://prove2.me/submissions/b6395705-5e81-4a39-8493-50811a6b0e5f

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_de.hex_c3.Thm_LinearMap_sin_angle_eq_norm_orthogonal_starProjection_span_singleton
import Theorems.hex_86.hex_8d.Thm_LinearMap_IsSymmetric_davisKahan_eigenvector_projection_of_gap_le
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
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {A0 B0 : V →ₗ[ℝ] V}
namespace LinearMap.IsSymmetric
theorem _root_.solution {n : ℕ}
    (hA : A0.IsSymmetric) (hB : B0.IsSymmetric) (hn : finrank ℝ V = n)
    (k : Fin n) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i : Fin n, i ≠ k →
      δ ≤ |hA.eigenvalues hn k - hA.eigenvalues hn i|) :
    Real.sin (InnerProductGeometry.angle
        (hA.eigenvectorBasis hn k) (hB.eigenvectorBasis hn k)) ≤
      2 * ‖(A0 - B0).toContinuousLinearMap‖ / δ := by
  rw [sin_angle_eq_norm_orthogonal_starProjection_span_singleton]
  · exact hA.davisKahan_eigenvector_projection_of_gap_le hB hn k hδ hgap
  · simp
  · simp
end LinearMap.IsSymmetric
