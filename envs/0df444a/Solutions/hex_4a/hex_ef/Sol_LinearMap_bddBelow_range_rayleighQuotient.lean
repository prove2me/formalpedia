-- Prove2me | solution 1 for LinearMap.bddBelow_range_rayleighQuotient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:11:11.198154+00:00
-- url     : https://prove2.me/submissions/bd25001a-4a54-4c5c-b3e1-491ad7244e01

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
    BddBelow (Set.range fun x : { x : E // x ≠ 0 } => LinearMap.rayleighQuotient T x) := by
  refine ⟨-‖T.toContinuousLinearMap‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  change -‖T.toContinuousLinearMap‖ ≤ LinearMap.rayleighQuotient T (x : E)
  rw [T.rayleighQuotient_toContinuousLinearMap (x : E)]
  have h := T.toContinuousLinearMap.rayleighQuotient_le_norm (x : E)
  exact neg_le.mp (le_trans (neg_le_abs _) h)
end LinearMap
