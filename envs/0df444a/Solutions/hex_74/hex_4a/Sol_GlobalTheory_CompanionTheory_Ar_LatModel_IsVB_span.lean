-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LatModel.IsVB_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:56:16.215951+00:00
-- url     : https://prove2.me/submissions/a6d88adb-404c-449c-818d-99f05d9393cb

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatModel
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.LatModel
theorem _root_.solution {L : Lat ξ E} {r : ℕ} {V : Submodule Ω E} (h : L.IsVB r V) (p : Cpt ξ) :
    Submodule.span Ω (L p : Set E) = V := by
  obtain ⟨U, hU, b, rfl, hb⟩ := h p trivial
  rw [(hb _ trivial hU).2, Submodule.span_span_of_tower]
end GlobalTheory.CompanionTheory.Ar.LatModel
