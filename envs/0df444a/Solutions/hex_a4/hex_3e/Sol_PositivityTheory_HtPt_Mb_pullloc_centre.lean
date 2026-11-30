-- Prove2me | solution 1 for PositivityTheory.HtPt.Mb.pullloc_centre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:48:43.722628+00:00
-- url     : https://prove2.me/submissions/80bc1f84-73b0-4c50-a7bc-8f5c33ece3fa

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f3.hex_a3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLCentre
import Definitions.hex_a6.hex_22.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaBase
import Definitions.hex_43.hex_c5.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLPulllocCentre
import Theorems.hex_cb.hex_6d.Thm_PositivityTheory_HtPt_Mb_LPulllocCentre_pullLoc_eq_span_centre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
namespace PositivityTheory.HtPt.Mb
theorem _root_.solution : ∀ (o : Type) [CommRing o] (Ω : Type) [Field Ω] [Algebra o Ω] (κ : Type) [Finite κ] (x : κ → Ω) (M : PModel o x) (E : Type) [AddCommGroup E] [Module Ω E] (L : Lat M.ξ E) (X' : Scheme.{0}) (Ω' : Type) [Field Ω'] (ξ' : Spec (CommRingCat.of Ω') ⟶ X') (i : Ω →+* Ω') (F : Type) [AddCommGroup F] [Module Ω' F] (j : E →+ F) (p₀ : Cpt M.ξ) (p' : Cpt ξ'), L.IsCohOn Set.univ → ((∀ a ∈ regAt M.ξ p₀, i a ∈ regAt ξ' p') ∧ ∀ a ∈ regAt M.ξ p₀, unitAt ξ' p' (i a) → unitAt M.ξ p₀ a) → L.pullLoc ξ' i j p' = Submodule.span (regAt ξ' p') (j '' (L p₀ : Set E)) :=
  @PositivityTheory.HtPt.Mb.LPulllocCentre.pullLoc_eq_span_centre
end PositivityTheory.HtPt.Mb
