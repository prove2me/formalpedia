-- Prove2me | solution 1 for LinearMap.maxSingularQuotientOn_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:44:22.447869+00:00
-- url     : https://prove2.me/submissions/f4ada125-fd10-4504-89cc-bd855750de6f

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_cb.hex_3b.Thm_LinearMap_bddAbove_range_singularQuotient
import Theorems.hex_2e.hex_6d.Thm_LinearMap_bddAbove_range_singularQuotientOn

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
namespace LinearMap
theorem _root_.solution [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] F) :
    maxSingularQuotientOn T (⊤ : Submodule 𝕜 E) =
      ⨆ x : { x : E // x ≠ 0 }, singularQuotient T x := by
  haveI : Nonempty { x : E // x ≠ 0 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨x, hx⟩⟩
  haveI : Nonempty { x : (⊤ : Submodule 𝕜 E) // (x : E) ≠ 0 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨⟨x, trivial⟩, hx⟩⟩
  unfold maxSingularQuotientOn
  apply le_antisymm
  · refine ciSup_le fun x => ?_
    exact le_ciSup (bddAbove_range_singularQuotient T) ⟨(x : E), x.property⟩
  · refine ciSup_le fun x => ?_
    exact le_ciSup (bddAbove_range_singularQuotientOn T (⊤ : Submodule 𝕜 E))
      ⟨⟨(x : E), trivial⟩, x.property⟩
end LinearMap
