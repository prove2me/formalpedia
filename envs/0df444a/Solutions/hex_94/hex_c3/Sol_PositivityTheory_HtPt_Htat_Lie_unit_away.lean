-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Lie.unit_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:09:24.384506+00:00
-- url     : https://prove2.me/submissions/4f448ce2-59fa-40f3-b236-5bf83ad4f082

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
import Definitions.hex_f6.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothGroupTangentLiftStatement
import Definitions.hex_da.hex_87.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieA
import Definitions.hex_57.hex_0c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieB
import Definitions.hex_ec.hex_52.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFin
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat
open PositivityTheory.HtPt.Htat.Lie
variable {S : Scheme.{0}} {G : Over S} [GrpObj G]
namespace PositivityTheory.HtPt.Htat.Lie
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] (f : R) :
    IsUnit (algebraMap R (Localization.Away (algebraMap R R' f)) f) := by
  rw [IsScalarTower.algebraMap_apply R R' (Localization.Away (algebraMap R R' f))]
  exact IsLocalization.Away.algebraMap_isUnit _
end PositivityTheory.HtPt.Htat.Lie
