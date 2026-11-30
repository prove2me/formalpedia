-- Prove2me | solution 1 for PositivityTheory.HtPt.Mb.LFlatten.Flatten.span_val_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:49:22.064421+00:00
-- url     : https://prove2.me/submissions/f91da9aa-d57e-47d2-94cb-e1a06857d374

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f3.hex_a3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLCentre
import Definitions.hex_a4.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_McCramer
import Definitions.hex_43.hex_c5.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLPulllocCentre
import Definitions.hex_a6.hex_22.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaBase
import Definitions.hex_4a.hex_96.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaSerre
import Definitions.hex_33.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLFlatten

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mb PositivityTheory.HtPt.Mb.LFlatten PositivityTheory.HtPt.Mb.LFlatten.Flatten
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]
namespace PositivityTheory.HtPt.Mb.LFlatten.Flatten
theorem _root_.solution (A : Subring Ω) (V : Submodule Ω E) {ι ι' : Type} (g : ι → V) (g' : ι' → V) :
    Submodule.span A (Set.range fun k => (g k : E)) = Submodule.span A (Set.range fun k => (g' k : E)) ↔
      Submodule.span A (Set.range g) = Submodule.span A (Set.range g') := by
  let φ : V →ₗ[A] E := V.subtype.restrictScalars A
  have hφ : Function.Injective φ := Subtype.val_injective
  have h : ∀ {ι : Type} (g : ι → V),
      Submodule.span A (Set.range fun k => (g k : E)) = (Submodule.span A (Set.range g)).map φ := by
    intro ι g
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [h, h]
  exact (Submodule.map_injective_of_injective hφ).eq_iff
end PositivityTheory.HtPt.Mb.LFlatten.Flatten
