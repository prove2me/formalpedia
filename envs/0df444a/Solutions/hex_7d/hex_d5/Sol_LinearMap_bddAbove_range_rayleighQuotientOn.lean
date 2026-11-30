-- Prove2me | solution 1 for LinearMap.bddAbove_range_rayleighQuotientOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:11:40.548866+00:00
-- url     : https://prove2.me/submissions/be299420-049e-4e1a-9305-8bdd8d0b8cd4

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_5e.hex_1f.Thm_LinearMap_bddAbove_range_rayleighQuotient

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
namespace LinearMap
theorem _root_.solution [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) (U : Submodule 𝕜 E) :
    BddAbove (Set.range fun x : { x : U // (x : E) ≠ 0 } => rayleighQuotient T x) := by
  obtain ⟨C, hC⟩ := bddAbove_range_rayleighQuotient T
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hC ⟨⟨(x : E), x.property⟩, rfl⟩
end LinearMap
