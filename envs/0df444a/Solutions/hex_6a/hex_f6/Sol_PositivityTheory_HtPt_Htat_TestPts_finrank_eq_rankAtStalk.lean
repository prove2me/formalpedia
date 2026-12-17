-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.TestPts.finrank_eq_rankAtStalk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:07:47.048282+00:00
-- url     : https://prove2.me/submissions/d27808ec-51de-4304-b51c-aaa1c5252267

import Mathlib
import Definitions.hex_0d.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfFin
import Definitions.hex_f1.hex_c5.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatRed
import Definitions.hex_b0.hex_0f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcField
import Definitions.hex_25.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatBcTors
import Definitions.hex_12.hex_9c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieIso
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieBc
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_1d.hex_60.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HTChartExists
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_ff.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateConstantDividesPSqStatement
import Definitions.hex_78.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TateIsoTorsionTowerStatement
import Definitions.hex_09.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionTowerWeilPairingStatement
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_bd.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelRankEqGeneric
import Definitions.hex_b2.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatTest
import Theorems.hex_64.hex_e8.Thm_GlobalTheory_AdaptedDet_isBaseChange
import Theorems.hex_e4.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_LieRank_finrank_eq_of_isBaseChange_fractionRing
import Theorems.hex_22.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_LieRank_finrank_of_isBaseChange
import Theorems.hex_dc.hex_22.Thm_GlobalTheory_IsLatticeEmb_isBaseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.TestPts
namespace PositivityTheory.HtPt.Htat.TestPts
theorem _root_.solution {A Q : Type} [CommRing A] [IsDomain A] [AddCommGroup Q] [Module A Q]
    [Module.Finite A Q] [Module.Projective A Q] (P : PrimeSpectrum A) :
    Module.finrank A Q = Module.rankAtStalk Q P := by
  have hbc := TensorProduct.isBaseChange A Q (FractionRing A)
  haveI := Module.finitePresentation_of_projective A Q
  rw [LieRank.finrank_eq_of_isBaseChange_fractionRing _ hbc,
    LieRank.finrank_of_isBaseChange _ hbc (IsLocalRing.closedPoint (FractionRing A))]
  exact (Module.isLocallyConstant_rankAtStalk (R := A) (M := Q)).apply_eq_of_preconnectedSpace _ _
end PositivityTheory.HtPt.Htat.TestPts
