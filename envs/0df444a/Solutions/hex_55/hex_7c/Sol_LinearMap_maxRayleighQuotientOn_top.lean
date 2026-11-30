-- Prove2me | solution 1 for LinearMap.maxRayleighQuotientOn_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:43:56.181843+00:00
-- url     : https://prove2.me/submissions/7a9d7b80-10bb-498b-ae07-aa48b3ad6043

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_5e.hex_1f.Thm_LinearMap_bddAbove_range_rayleighQuotient
import Theorems.hex_7d.hex_d5.Thm_LinearMap_bddAbove_range_rayleighQuotientOn

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
namespace LinearMap
theorem _root_.solution [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] E) :
    maxRayleighQuotientOn T (⊤ : Submodule 𝕜 E) =
      ⨆ x : { x : E // x ≠ 0 }, rayleighQuotient T x := by
  haveI : Nonempty { x : E // x ≠ 0 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨x, hx⟩⟩
  haveI : Nonempty { x : (⊤ : Submodule 𝕜 E) // (x : E) ≠ 0 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨⟨x, trivial⟩, hx⟩⟩
  unfold maxRayleighQuotientOn
  apply le_antisymm
  · refine ciSup_le fun x => ?_
    exact le_ciSup (bddAbove_range_rayleighQuotient T) ⟨(x : E), x.property⟩
  · refine ciSup_le fun x => ?_
    exact le_ciSup (bddAbove_range_rayleighQuotientOn T (⊤ : Submodule 𝕜 E))
      ⟨⟨(x : E), trivial⟩, x.property⟩
end LinearMap
