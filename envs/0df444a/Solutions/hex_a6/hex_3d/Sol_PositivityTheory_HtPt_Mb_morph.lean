-- Prove2me | solution 1 for PositivityTheory.HtPt.Mb.morph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:59:57.920632+00:00
-- url     : https://prove2.me/submissions/b68051ab-33c4-4132-9b07-40505c5444b5

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_a6.hex_22.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaBase
import Definitions.hex_69.hex_06.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegularStatement
import Definitions.hex_c2.hex_eb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLMorph
import Theorems.hex_55.hex_80.Thm_PositivityTheory_HtPt_Mb_LMorph_ChMorph_existsUnique_dominates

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
theorem _root_.solution : ∀ (o : Type) [CommRing o] (Ω : Type) [Field Ω] [Algebra o Ω] (κ : Type) [Finite κ] (x : κ → Ω) (M : PModel o x) (o' : Type) [CommRing o'] (Ω' : Type) [Field Ω'] [Algebra o' Ω'] (κ' : Type) [Finite κ'] (y : κ' → Ω') (M' : PModel o' y) (i : Ω →+* Ω'), (∀ p', p' ∈ ctrSet o x i M'.ξ) → ∃! f : M'.X ⟶ M.X, Dominates M'.ξ M.ξ f i :=
  @PositivityTheory.HtPt.Mb.LMorph.ChMorph.existsUnique_dominates
end PositivityTheory.HtPt.Mb
