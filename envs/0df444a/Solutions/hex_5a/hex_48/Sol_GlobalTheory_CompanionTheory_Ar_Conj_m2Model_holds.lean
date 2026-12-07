-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.m2Model_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:03:13.212725+00:00
-- url     : https://prove2.me/submissions/d1a47d93-14d8-492c-a93b-9cc4ae84ea18

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_06.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_M2ModelOfCurveBoundStatement
import Definitions.hex_a4.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_M2CurveEstablishedStatement
import Definitions.hex_f0.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_M2ModelEstablished
import Theorems.hex_0e.hex_7d.Thm_GlobalTheory_T_curveSemiAbelianConjecture
import Theorems.hex_c1.hex_d9.Thm_GlobalTheory_T_rootLineDeRhamModel_of_curveSemiAbelian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj
namespace GlobalTheory.CompanionTheory.Ar.Conj
theorem _root_.solution : RootLineDeRhamModel := GlobalTheory.T.rootLineDeRhamModel_of_curveSemiAbelian GlobalTheory.T.curveSemiAbelianConjecture
end GlobalTheory.CompanionTheory.Ar.Conj
