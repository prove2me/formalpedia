-- Prove2me | solution 1 for LinearMap.singularCourantFischerMaxMin_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:26:32.898307+00:00
-- url     : https://prove2.me/submissions/83da3c6d-1a67-41ec-89ea-b6eea4041df0

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_ec.hex_d4.Thm_Submodule_exists_span_singleton_eq_of_finrank_eq_one
import Theorems.hex_cb.hex_3b.Thm_LinearMap_bddAbove_range_singularQuotient
import Theorems.hex_f0.hex_b0.Thm_LinearMap_minSingularQuotientOn_span_singleton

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
    singularCourantFischerMaxMin T 1 =
      ⨆ x : { x : E // x ≠ 0 }, singularQuotient T x := by
  haveI : Nonempty { U : Submodule 𝕜 E // finrank 𝕜 U = 1 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨𝕜 ∙ x, finrank_span_singleton hx⟩⟩
  haveI : Nonempty { x : E // x ≠ 0 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨x, hx⟩⟩
  unfold singularCourantFischerMaxMin
  apply le_antisymm
  · refine ciSup_le fun U => ?_
    obtain ⟨x, hxU, hx0, hspan_eq⟩ :=
      Submodule.exists_span_singleton_eq_of_finrank_eq_one (𝕜 := 𝕜) (E := E)
        (U : Submodule 𝕜 E) U.property
    rw [← hspan_eq, minSingularQuotientOn_span_singleton T hx0]
    exact le_ciSup (bddAbove_range_singularQuotient T) ⟨x, hx0⟩
  · have hbd :
        BddAbove (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = 1 } =>
          minSingularQuotientOn T U) := by
      refine ⟨⨆ x : { x : E // x ≠ 0 }, singularQuotient T x, ?_⟩
      rintro _ ⟨U, rfl⟩
      obtain ⟨x, hxU, hx0, hspan_eq⟩ :=
        Submodule.exists_span_singleton_eq_of_finrank_eq_one (𝕜 := 𝕜) (E := E) U U.property
      change minSingularQuotientOn T (U : Submodule 𝕜 E) ≤
        ⨆ x : { x : E // x ≠ 0 }, singularQuotient T x
      rw [← hspan_eq, minSingularQuotientOn_span_singleton T hx0]
      exact le_ciSup (bddAbove_range_singularQuotient T) ⟨x, hx0⟩
    refine ciSup_le fun x => ?_
    calc
      singularQuotient T (x : E) =
          minSingularQuotientOn T (𝕜 ∙ (x : E)) := by
        rw [minSingularQuotientOn_span_singleton T x.property]
      _ ≤ ⨆ U : { U : Submodule 𝕜 E // finrank 𝕜 U = 1 }, minSingularQuotientOn T U := by
        exact le_ciSup hbd ⟨𝕜 ∙ (x : E), finrank_span_singleton x.property⟩
end LinearMap
