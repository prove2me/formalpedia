-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TwModule.twMod_finite_projective_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:36:47.753407+00:00
-- url     : https://prove2.me/submissions/ca2938b5-0883-440d-94f2-8830dc086f4a

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_2e.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistedModuleFiniteProjectiveRank
import Theorems.hex_3b.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_TwModule_finite_twMod
import Theorems.hex_e0.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_TwModule_projective_twMod
import Theorems.hex_ea.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_TwModule_finrank_twMod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar.TwModule
theorem _root_.solution :
    ∀ (O : Type) [CommRing O] [IsDomain O] (s : O ≃+* O) (L : Type) [AddCommGroup L] [Module O L]
      [Module.Finite O L] [Module.Projective O L],
      Module.Finite O (TwMod s L) ∧ Module.Projective O (TwMod s L) ∧
        Module.finrank O (TwMod s L) = Module.finrank O L := by
  intro O _ _ s L _ _ _ _
  exact ⟨finite_twMod s L, projective_twMod s L, finrank_twMod s L⟩
end GlobalTheory.CompanionTheory.Ar.TwModule
