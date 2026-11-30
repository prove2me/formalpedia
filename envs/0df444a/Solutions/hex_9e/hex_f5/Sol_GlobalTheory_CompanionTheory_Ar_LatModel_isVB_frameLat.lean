-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LatModel.isVB_frameLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:58:01.26175+00:00
-- url     : https://prove2.me/submissions/67addab4-4ab6-4d03-96b4-f6ad1835e6de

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
theorem _root_.solution {r : ℕ} {b : Fin r → E} (hb : LinearIndependent Ω b) :
    (frameLat ξ b).IsVB r (Submodule.span Ω (Set.range b)) :=
  fun _ _ => ⟨⊤, trivial, b, rfl, fun _ _ _ => ⟨hb, rfl⟩⟩
end GlobalTheory.CompanionTheory.Ar.LatModel
