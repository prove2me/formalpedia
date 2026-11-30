-- Prove2me | solution 1 for LinearMap.eckartYoungMirsky_hdp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:50:10.288065+00:00
-- url     : https://prove2.me/submissions/fd183875-9539-4906-a523-12404ecd8fea

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Theorems.hex_45.hex_20.Thm_LinearMap_finrank_range_eckartYoungMirskyApproximant_eq_of_le_finrank_range
import Theorems.hex_f4.hex_e0.Thm_LinearMap_eckartYoungMirsky_opNorm_lower_bound_of_finrank_range_eq
import Theorems.hex_ad.hex_13.Thm_LinearMap_eckartYoungMirskyApproximant_opNorm_error_eq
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
    (T : E →ₗ[𝕜] F) {n k : ℕ} (hTrank : finrank 𝕜 T.range = n)
    (hk : k ≤ n) :
    ∃ B : E →ₗ[𝕜] F,
      finrank 𝕜 B.range = k ∧
        ‖(T - B).toContinuousLinearMap‖ = T.singularValues k ∧
          ∀ C : E →ₗ[𝕜] F, finrank 𝕜 C.range = k →
            T.singularValues k ≤ ‖(T - C).toContinuousLinearMap‖ := by
  let d := finrank 𝕜 E
  have hd : finrank 𝕜 E = d := rfl
  have hn_le_d : n ≤ d := by
    have h := T.finrank_range_add_finrank_ker
    rw [hTrank] at h
    omega
  by_cases hkn : k < n
  · have hkdim : k ≤ d := hk.trans hn_le_d
    have hkd : k < d := hkn.trans_le hn_le_d
    refine ⟨T.eckartYoungMirskyApproximant hd hkdim, ?_, ?_, ?_⟩
    · exact finrank_range_eckartYoungMirskyApproximant_eq_of_le_finrank_range
        T hd hkdim (by rwa [hTrank])
    · exact eckartYoungMirskyApproximant_opNorm_error_eq T hd hkd
    · intro C hC
      exact eckartYoungMirsky_opNorm_lower_bound_of_finrank_range_eq T C hd hkd hC
  · have hk_eq : (k : ℕ) = n := by omega
    refine ⟨T, ?_, ?_, ?_⟩
    · simpa [hk_eq] using hTrank
    · have hsing : T.singularValues (k : ℕ) = 0 := by
        rw [hk_eq]
        simpa [hTrank] using T.singularValues_finrank_range_self
      simp [hsing]
    · intro C hC
      have hsing : T.singularValues (k : ℕ) = 0 := by
        rw [hk_eq]
        simpa [hTrank] using T.singularValues_finrank_range_self
      simp [hsing]
end LinearMap
