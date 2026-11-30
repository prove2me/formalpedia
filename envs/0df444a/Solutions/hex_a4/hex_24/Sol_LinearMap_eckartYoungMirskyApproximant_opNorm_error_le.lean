-- Prove2me | solution 1 for LinearMap.eckartYoungMirskyApproximant_opNorm_error_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:48:39.187374+00:00
-- url     : https://prove2.me/submissions/85298ef7-1f4d-4ed8-8228-4089f21782d0

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Theorems.hex_1d.hex_88.Thm_LinearMap_IsSymmetric_leadingEigenSubspace_orthogonal_le_trailingEigenSubspace
import Theorems.hex_43.hex_ff.Thm_LinearMap_singularQuotient_le_singularValues_of_mem_gram_trailingEigenSubspace
import Theorems.hex_cb.hex_ff.Thm_Matrix_singularValues_nonneg
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
namespace LinearMap
theorem _root_.solution
    (T : E →ₗ[𝕜] F) {n k : ℕ} (hn : finrank 𝕜 E = n) (hk : k < n) :
    ‖(T - T.eckartYoungMirskyApproximant hn (Nat.le_of_lt hk)).toContinuousLinearMap‖ ≤
      T.singularValues k := by
  let i : Fin n := ⟨k, hk⟩
  let L : Submodule 𝕜 E :=
    T.isSymmetric_adjoint_comp_self.leadingEigenSubspace hn (Nat.le_of_lt hk)
  haveI : CompleteSpace L := FiniteDimensional.complete 𝕜 L
  let B : E →ₗ[𝕜] F := T.eckartYoungMirskyApproximant hn (Nat.le_of_lt hk)
  refine ((T - B).toContinuousLinearMap).opNorm_le_bound (T.singularValues_nonneg k) ?_
  intro x
  change ‖(T - B) x‖ ≤ T.singularValues k * ‖x‖
  let y : E := x - L.starProjection x
  have h_apply : (T - B) x = T y := by
    simp [B, eckartYoungMirskyApproximant, L, y, LinearMap.sub_apply, map_sub]
  rw [h_apply]
  by_cases hy0 : y = 0
  · rw [hy0, map_zero, norm_zero]
    exact mul_nonneg (T.singularValues_nonneg k) (norm_nonneg x)
  have hyOrth : y ∈ Lᗮ := by
    simp [y]
  have hyTrailing :
      y ∈ T.isSymmetric_adjoint_comp_self.trailingEigenSubspace hn i := by
    simpa [L, i] using
      T.isSymmetric_adjoint_comp_self.leadingEigenSubspace_orthogonal_le_trailingEigenSubspace
        hn i hyOrth
  have hquot : singularQuotient T y ≤ T.singularValues k := by
    simpa [i] using
      singularQuotient_le_singularValues_of_mem_gram_trailingEigenSubspace T hn i hyTrailing hy0
  have hTy : ‖T y‖ ≤ T.singularValues k * ‖y‖ := by
    unfold singularQuotient at hquot
    exact (div_le_iff₀ (norm_pos_iff.mpr hy0)).mp hquot
  have hnorm_y : ‖y‖ ≤ ‖x‖ := by
    have hproj : Lᗮ.starProjection x = y := by
      simp [y]
    calc
      ‖y‖ = ‖Lᗮ.starProjection x‖ := by rw [← hproj]
      _ ≤ ‖x‖ := Submodule.norm_starProjection_apply_le (K := Lᗮ) x
  exact hTy.trans (mul_le_mul_of_nonneg_left hnorm_y (T.singularValues_nonneg k))
end LinearMap
