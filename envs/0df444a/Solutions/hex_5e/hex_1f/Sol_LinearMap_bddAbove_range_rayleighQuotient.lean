-- Prove2me | solution 1 for LinearMap.bddAbove_range_rayleighQuotient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:11:10.548185+00:00
-- url     : https://prove2.me/submissions/0d2cf665-e9fc-45be-9be3-02c46e221979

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
    (T : E →ₗ[𝕜] E) :
    BddAbove (Set.range fun x : { x : E // x ≠ 0 } => LinearMap.rayleighQuotient T x) := by
  refine ⟨‖T.toContinuousLinearMap‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  change LinearMap.rayleighQuotient T (x : E) ≤ ‖T.toContinuousLinearMap‖
  rw [T.rayleighQuotient_toContinuousLinearMap (x : E)]
  exact le_trans (le_abs_self _)
    (T.toContinuousLinearMap.rayleighQuotient_le_norm (x : E))
end LinearMap
