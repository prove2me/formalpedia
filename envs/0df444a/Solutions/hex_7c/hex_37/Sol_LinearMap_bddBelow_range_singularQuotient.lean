-- Prove2me | solution 1 for LinearMap.bddBelow_range_singularQuotient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:11:13.470583+00:00
-- url     : https://prove2.me/submissions/8ba3eacb-dbe6-4927-9ed2-079fe6f8b587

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
    (T : E →ₗ[𝕜] F) :
    BddBelow (Set.range fun x : { x : E // x ≠ 0 } => singularQuotient T x) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, rfl⟩
  unfold singularQuotient
  positivity
end LinearMap
