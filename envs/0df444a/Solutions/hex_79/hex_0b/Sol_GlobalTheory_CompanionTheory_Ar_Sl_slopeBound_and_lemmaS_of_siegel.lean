-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.slopeBound_and_lemmaS_of_siegel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T02:36:13.86073+00:00
-- url     : https://prove2.me/submissions/c15e7156-5cbd-4f9e-8a76-2a550f24b808

import Mathlib
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_8b.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SlopeBoundOfLargeDegreeLineStatement
import Definitions.hex_34.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KeyDegreeOfBadReductionStatement
import Definitions.hex_13.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KeyBadReductionHoldsStatement
import Definitions.hex_80.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SlopeBoundOfLineLargeDegree
import Theorems.hex_90.hex_0f.Thm_GlobalTheory_T_key_bad_reduction_holds
import Theorems.hex_7d.hex_bd.Thm_GlobalTheory_T_key_degree_of_bad_reduction
import Theorems.hex_28.hex_dd.Thm_GlobalTheory_T_slope_bound_of_large_degree_line


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
namespace GlobalTheory.CompanionTheory.Ar.Sl
theorem _root_.solution :
    LineOfLargeDegree.Statement → SlopeBoundSt ∧ Prov.LemmaS := fun hS =>
  GlobalTheory.T.slope_bound_of_large_degree_line hS (GlobalTheory.T.key_degree_of_bad_reduction GlobalTheory.T.key_bad_reduction_holds)
end GlobalTheory.CompanionTheory.Ar.Sl
