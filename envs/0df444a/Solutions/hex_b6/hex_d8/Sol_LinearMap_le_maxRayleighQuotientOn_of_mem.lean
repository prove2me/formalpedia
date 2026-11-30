-- Prove2me | solution 1 for LinearMap.le_maxRayleighQuotientOn_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:43:45.970262+00:00
-- url     : https://prove2.me/submissions/5fe67797-584b-42c2-b888-4bd477a70a81

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_7d.hex_d5.Thm_LinearMap_bddAbove_range_rayleighQuotientOn

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
namespace LinearMap
theorem _root_.solution [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) {U : Submodule 𝕜 E} {x : E} (hxU : x ∈ U) (hx0 : x ≠ 0) :
    rayleighQuotient T x ≤ maxRayleighQuotientOn T U := by
  exact le_ciSup (bddAbove_range_rayleighQuotientOn T U) ⟨⟨x, hxU⟩, hx0⟩
end LinearMap
