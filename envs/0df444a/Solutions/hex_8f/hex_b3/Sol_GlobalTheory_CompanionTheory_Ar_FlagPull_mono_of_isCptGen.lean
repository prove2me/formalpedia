-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagPull.mono_of_isCptGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:44:04.093449+00:00
-- url     : https://prove2.me/submissions/9902634d-8cea-4187-b1c2-58c8a683ce76

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Theorems.hex_b6.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_genMap_bijective
import Theorems.hex_4e.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_mono_spec_comp
import Theorems.hex_3c.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_RegAtDom_spec_genMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPull
variable {X : Scheme.{0}} {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂]
namespace GlobalTheory.CompanionTheory.Ar.FlagPull
theorem _root_.solution {ξ : Spec (CommRingCat.of Ω₁) ⟶ X} (hg : IsCptGen ξ) : Mono ξ := by
  have hb := genMap_bijective hg ⟨genPt ξ, specializes_rfl⟩ rfl
  have hs := RegAtDom.spec_genMap ξ (genPt ξ) specializes_rfl
  exact mono_spec_comp (R := X.presheaf.stalk (genPt ξ)) _ hb (X.fromSpecStalk (genPt ξ)) hs
end GlobalTheory.CompanionTheory.Ar.FlagPull
