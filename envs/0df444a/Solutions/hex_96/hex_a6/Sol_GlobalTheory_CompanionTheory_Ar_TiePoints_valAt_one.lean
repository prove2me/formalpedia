-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TiePoints.valAt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:55:00.794053+00:00
-- url     : https://prove2.me/submissions/f51210c5-433f-435d-94cb-0aee0aaa09a4

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_1f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHomStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_3a.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUnique
import Theorems.hex_36.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_ValHom_exists_valAt_hom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePoints
open AlgebraicGeometry CategoryTheory MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {R : Type} [CommRing R] [IsLocalRing R] {z : Spec (CommRingCat.of R) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.TiePoints
theorem _root_.solution (hξ : IsCptGen ξ) (h : genPt ξ ⤳ centre z) : ValAt ξ z (1 : Ω) (1 : R) := by
  obtain ⟨φ, h1, _⟩ := ValHom.exists_valAt_hom X Ω ξ R z h hξ
  refine (h1 _ _).2 ⟨one_mem _, ?_⟩
  exact map_one φ
end GlobalTheory.CompanionTheory.Ar.TiePoints
