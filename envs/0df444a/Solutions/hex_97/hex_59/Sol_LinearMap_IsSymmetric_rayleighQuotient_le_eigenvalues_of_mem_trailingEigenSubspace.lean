-- Prove2me | solution 1 for LinearMap.IsSymmetric.rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:46:29.329163+00:00
-- url     : https://prove2.me/submissions/79801847-e65d-4186-9d4b-b5223edc0166

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_74.hex_5c.Thm_LinearMap_IsSymmetric_re_inner_apply_self_eq_sum_eigenvalues_mul_norm_sq_repr
import Theorems.hex_d9.hex_13.Thm_LinearMap_IsSymmetric_norm_sq_eq_sum_norm_sq_repr
import Theorems.hex_b5.hex_db.Thm_LinearMap_IsSymmetric_eigenvectorBasis_repr_eq_zero_of_mem_trailingEigenSubspace
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
open LinearMap.IsSymmetric
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E}
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y
namespace LinearMap.IsSymmetric
theorem _root_.solution {n : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (i : Fin n)
    {x : E} (hx : x ∈ hT.trailingEigenSubspace hn i) (hx0 : x ≠ 0) :
    LinearMap.rayleighQuotient T x ≤ hT.eigenvalues hn i := by
  let b := hT.eigenvectorBasis hn
  have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  have hsum :
      RCLike.re (inner 𝕜 (T x) x) ≤ hT.eigenvalues hn i * ‖x‖ ^ 2 := by
    calc
      RCLike.re (inner 𝕜 (T x) x) =
          ∑ j : Fin n, hT.eigenvalues hn j * ‖b.repr x j‖ ^ 2 := by
        rw [hT.re_inner_apply_self_eq_sum_eigenvalues_mul_norm_sq_repr hn x]
      _ ≤ ∑ j : Fin n, hT.eigenvalues hn i * ‖b.repr x j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hij : i ≤ j
        · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hij) (sq_nonneg _)
        · have hj : j.1 < i.1 := by
            change ¬i.1 ≤ j.1 at hij
            omega
          have hsupp : b.repr x j = 0 :=
            hT.eigenvectorBasis_repr_eq_zero_of_mem_trailingEigenSubspace hn i hj hx
          simp [hsupp]
      _ = hT.eigenvalues hn i * ∑ j : Fin n, ‖b.repr x j‖ ^ 2 := by
        rw [Finset.mul_sum]
      _ = hT.eigenvalues hn i * ‖x‖ ^ 2 := by
        rw [hT.norm_sq_eq_sum_norm_sq_repr hn x]
  unfold LinearMap.rayleighQuotient
  exact (div_le_iff₀ hnorm_pos).2 hsum
end LinearMap.IsSymmetric
