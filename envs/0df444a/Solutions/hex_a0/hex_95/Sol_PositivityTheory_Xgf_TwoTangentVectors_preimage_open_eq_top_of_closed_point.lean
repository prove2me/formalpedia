-- Prove2me | solution 1 for PositivityTheory.Xgf.TwoTangentVectors.preimage_open_eq_top_of_closed_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:23:39.178446+00:00
-- url     : https://prove2.me/submissions/9d78b68f-063d-4fb1-af59-babb7c0e9c38

import Definitions.hex_21.hex_bc.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RetractionTwoProjectionOne
import Definitions.hex_d0.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartX
import Definitions.hex_0a.hex_2a.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GDerivLin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.TwoTangentVectors
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] (x : Sp ℂ ⟶ X)
namespace PositivityTheory.Xgf.TwoTangentVectors
theorem _root_.solution {Y : Scheme.{0}} (F : Spec (CommRingCat.of D2) ⟶ Y) (U : Y.Opens)
    (hc : IsLocalRing.closedPoint D2 ∈ F ⁻¹ᵁ U) : ⊤ ≤ F ⁻¹ᵁ U :=
  fun p _ => (IsLocalRing.specializes_closedPoint p).mem_open (F ⁻¹ᵁ U).isOpen hc
end PositivityTheory.Xgf.TwoTangentVectors
