-- Prove2me | solution 1 for LinearMap.IsSymmetric.mul_norm_le_norm_shifted_apply_of_mem_spectralSubspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:52:18.560011+00:00
-- url     : https://prove2.me/submissions/879e38cc-eed6-41ab-bc71-19744e25db96

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_e7.hex_dc.Thm_LinearMap_IsSymmetric_eigenvectorBasis_repr_eq_zero_of_mem_spectralSubspace
import Theorems.hex_73.hex_2a.Thm_LinearMap_IsSymmetric_eigenvectorBasis_repr_shifted_apply
import Theorems.hex_d9.hex_13.Thm_LinearMap_IsSymmetric_norm_sq_eq_sum_norm_sq_repr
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
theorem _root_.solution {n : ℕ}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) {J : Set ℝ} {c r : ℝ}
    (hr : 0 ≤ r) (hJ : ∀ i : Fin n, hA.eigenvalues hn i ∈ J →
      r ≤ |hA.eigenvalues hn i - c|) {x : E}
    (hx : x ∈ hA.spectralSubspace hn J) :
    r * ‖x‖ ≤ ‖(A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) x‖ := by
  let b := hA.eigenvectorBasis hn
  let T : E →ₗ[𝕜] E := A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)
  have hterm : ∀ i : Fin n,
      r ^ 2 * ‖b.repr x i‖ ^ 2 ≤ ‖b.repr (T x) i‖ ^ 2 := by
    intro i
    by_cases hi : hA.eigenvalues hn i ∈ J
    · have hcoeff :
          r ≤ ‖(((hA.eigenvalues hn i - c : ℝ) : 𝕜))‖ := by
        rw [RCLike.norm_ofReal]
        exact hJ i hi
      rw [show T x = (A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) x by rfl]
      rw [hA.eigenvectorBasis_repr_shifted_apply hn c x i]
      calc
        r ^ 2 * ‖b.repr x i‖ ^ 2 ≤
            ‖(((hA.eigenvalues hn i - c : ℝ) : 𝕜))‖ ^ 2 * ‖b.repr x i‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_right
            ((sq_le_sq₀ hr (norm_nonneg _)).mpr hcoeff) (sq_nonneg _)
        _ = ‖(((hA.eigenvalues hn i - c : ℝ) : 𝕜) * b.repr x i)‖ ^ 2 := by
          rw [norm_mul]
          ring
    · have hzero : b.repr x i = 0 :=
        hA.eigenvectorBasis_repr_eq_zero_of_mem_spectralSubspace hn hi hx
      simp [hzero]
  have hsq :
      (r * ‖x‖) ^ 2 ≤ ‖T x‖ ^ 2 := by
    calc
      (r * ‖x‖) ^ 2 = r ^ 2 * ‖x‖ ^ 2 := by
        ring
      _ = r ^ 2 * ∑ i : Fin n, ‖b.repr x i‖ ^ 2 := by
        rw [hA.norm_sq_eq_sum_norm_sq_repr hn x]
      _ = ∑ i : Fin n, r ^ 2 * ‖b.repr x i‖ ^ 2 := by
        rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin n, ‖b.repr (T x) i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = ‖T x‖ ^ 2 := by
        rw [hA.norm_sq_eq_sum_norm_sq_repr hn (T x)]
  exact (sq_le_sq₀ (mul_nonneg hr (norm_nonneg x)) (norm_nonneg _)).mp hsq
end LinearMap.IsSymmetric
