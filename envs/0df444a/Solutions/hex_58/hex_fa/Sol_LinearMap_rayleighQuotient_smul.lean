-- Prove2me | solution 1 for LinearMap.rayleighQuotient_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:43:45.248275+00:00
-- url     : https://prove2.me/submissions/cfeeeabe-3c2c-464c-abca-3c67f71c5a83

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_3c.hex_3d.Thm_LinearMap_rayleighQuotient_toContinuousLinearMap

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
namespace LinearMap
theorem _root_.solution [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) (x : E) {c : 𝕜} (hc : c ≠ 0) :
    rayleighQuotient T (c • x) = rayleighQuotient T x := by
  rw [T.rayleighQuotient_toContinuousLinearMap (c • x),
    T.rayleighQuotient_toContinuousLinearMap x]
  exact T.toContinuousLinearMap.rayleigh_smul x hc
end LinearMap
