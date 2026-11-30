-- Prove2me | solution 1 for LinearMap.minSingularQuotientOn_le_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:43:57.32267+00:00
-- url     : https://prove2.me/submissions/4706dd47-56f0-4b66-8b1e-9ea3cafac34a

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_ce.hex_53.Thm_LinearMap_bddBelow_range_singularQuotientOn

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
namespace LinearMap
theorem _root_.solution [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] F) {U : Submodule 𝕜 E} {x : E} (hxU : x ∈ U) (hx0 : x ≠ 0) :
    minSingularQuotientOn T U ≤ singularQuotient T x := by
  exact ciInf_le (bddBelow_range_singularQuotientOn T U) ⟨⟨x, hxU⟩, hx0⟩
end LinearMap
