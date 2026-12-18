-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.KP.key_bad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T23:37:27.153669+00:00
-- url     : https://prove2.me/submissions/8d10e7dd-276c-464b-8d9e-70ed8ee83081

import Mathlib
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_c8.hex_ff.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_LieMultComp
import Definitions.hex_2a.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KeyBadReductionHolds
import Theorems.hex_b1.hex_1d.Thm_PositivityTheory_HtPt_Kftwo_kp
import Theorems.hex_3a.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_kp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.KP
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
namespace GlobalTheory.CompanionTheory.Ar.Sl.KP
theorem _root_.solution : KeyBadSt := PositivityTheory.HtPt.Kftwo.kp
end GlobalTheory.CompanionTheory.Ar.Sl.KP
