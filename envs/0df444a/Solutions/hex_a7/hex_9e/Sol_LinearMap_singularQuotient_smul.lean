-- Prove2me | solution 1 for LinearMap.singularQuotient_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:43:56.745798+00:00
-- url     : https://prove2.me/submissions/66de8e8b-9b2d-4417-a42b-257c4b00c952

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
namespace LinearMap
theorem _root_.solution [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) (x : E) {c : 𝕜} (hc : c ≠ 0) :
    singularQuotient T (c • x) = singularQuotient T x := by
  unfold singularQuotient
  rw [map_smul, norm_smul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)]
end LinearMap
