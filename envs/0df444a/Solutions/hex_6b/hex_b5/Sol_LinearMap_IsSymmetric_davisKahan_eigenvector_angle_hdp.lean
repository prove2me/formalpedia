-- Prove2me | solution 1 for LinearMap.IsSymmetric.davisKahan_eigenvector_angle_hdp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:28:13.347129+00:00
-- url     : https://prove2.me/submissions/43238448-c2dc-4fbc-a78b-bd287e1bec54

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_9b.hex_24.Thm_LinearMap_IsSymmetric_davisKahan_eigenvector_angle_of_gap_le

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
    (hgap : IsLeast
      ((fun i : { i : Fin n // i ≠ k } =>
        |hA.eigenvalues hn k - hA.eigenvalues hn i.1|) '' Set.univ) δ) :
    Real.sin (InnerProductGeometry.angle
        (hA.eigenvectorBasis hn k) (hB.eigenvectorBasis hn k)) ≤
      2 * ‖(A0 - B0).toContinuousLinearMap‖ / δ := by
  exact hA.davisKahan_eigenvector_angle_of_gap_le hB hn k hδ fun i hi =>
    hgap.2 ⟨⟨i, hi⟩, Set.mem_univ _, rfl⟩
end LinearMap.IsSymmetric
