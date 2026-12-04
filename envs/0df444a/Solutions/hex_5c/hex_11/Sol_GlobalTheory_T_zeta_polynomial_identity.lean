-- Prove2me | solution 1 for GlobalTheory.T.zeta_polynomial_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:21:29.680634+00:00
-- url     : https://prove2.me/submissions/1dc726f3-cb54-44c8-8a9c-6c608f63f42a

import Mathlib
import Definitions.hex_8d.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramFrameIdentities
import Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
import Definitions.hex_d9.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramFrameIdentitiesStatement
import Theorems.hex_6f.hex_70.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_zp_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ZpEq := by
  first | exact @GlobalTheory.CompanionTheory.ColumnSplitting.zp_eq | exact GlobalTheory.CompanionTheory.ColumnSplitting.zp_eq | (intros; apply GlobalTheory.CompanionTheory.ColumnSplitting.zp_eq <;> assumption)
end _root_.GlobalTheory.T
