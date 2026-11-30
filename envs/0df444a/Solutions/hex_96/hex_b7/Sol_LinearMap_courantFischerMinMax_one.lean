-- Prove2me | solution 1 for LinearMap.courantFischerMinMax_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:45:18.161355+00:00
-- url     : https://prove2.me/submissions/bd574b0c-30c9-42b8-bba3-946a36e94c4f

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_ec.hex_d4.Thm_Submodule_exists_span_singleton_eq_of_finrank_eq_one
import Theorems.hex_4a.hex_ef.Thm_LinearMap_bddBelow_range_rayleighQuotient
import Theorems.hex_28.hex_e1.Thm_LinearMap_maxRayleighQuotientOn_span_singleton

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
    courantFischerMinMax T 1 =
      ⨅ x : { x : E // x ≠ 0 }, rayleighQuotient T x := by
  haveI : Nonempty { U : Submodule 𝕜 E // finrank 𝕜 U = 1 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨𝕜 ∙ x, finrank_span_singleton hx⟩⟩
  haveI : Nonempty { x : E // x ≠ 0 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨x, hx⟩⟩
  unfold courantFischerMinMax
  have hbd :
      BddBelow (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = 1 } =>
        maxRayleighQuotientOn T U) := by
    refine ⟨⨅ x : { x : E // x ≠ 0 }, rayleighQuotient T x, ?_⟩
    rintro _ ⟨U, rfl⟩
    obtain ⟨x, hxU, hx0, hspan_eq⟩ :=
      Submodule.exists_span_singleton_eq_of_finrank_eq_one (𝕜 := 𝕜) (E := E) U U.property
    change (⨅ x : { x : E // x ≠ 0 }, rayleighQuotient T x) ≤
      maxRayleighQuotientOn T (U : Submodule 𝕜 E)
    rw [← hspan_eq, maxRayleighQuotientOn_span_singleton T hx0]
    exact ciInf_le (bddBelow_range_rayleighQuotient T) ⟨x, hx0⟩
  apply le_antisymm
  · refine le_ciInf fun x => ?_
    calc
      (⨅ U : { U : Submodule 𝕜 E // finrank 𝕜 U = 1 }, maxRayleighQuotientOn T U) ≤
          maxRayleighQuotientOn T (𝕜 ∙ (x : E)) := by
        exact ciInf_le hbd ⟨𝕜 ∙ (x : E), finrank_span_singleton x.property⟩
      _ = rayleighQuotient T (x : E) := by
        rw [maxRayleighQuotientOn_span_singleton T x.property]
  · refine le_ciInf fun U => ?_
    obtain ⟨x, hxU, hx0, hspan_eq⟩ :=
      Submodule.exists_span_singleton_eq_of_finrank_eq_one (𝕜 := 𝕜) (E := E)
        (U : Submodule 𝕜 E) U.property
    rw [← hspan_eq, maxRayleighQuotientOn_span_singleton T hx0]
    exact ciInf_le (bddBelow_range_rayleighQuotient T) ⟨x, hx0⟩
end LinearMap
