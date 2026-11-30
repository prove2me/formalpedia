-- Prove2me | solution 1 for LinearMap.rayleighQuotient_eq_of_mem_span_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:44:10.845163+00:00
-- url     : https://prove2.me/submissions/83e3a38a-2cfa-4c33-b21e-3e76638e4cd8

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_58.hex_fa.Thm_LinearMap_rayleighQuotient_smul
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
namespace LinearMap
theorem _root_.solution [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) {x y : E} (hy : y ∈ 𝕜 ∙ x) (hy0 : y ≠ 0) :
    rayleighQuotient T y = rayleighQuotient T x := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hc : c ≠ 0 := by
    intro hc
    exact hy0 (by simp [hc])
  exact rayleighQuotient_smul T x hc
end LinearMap
