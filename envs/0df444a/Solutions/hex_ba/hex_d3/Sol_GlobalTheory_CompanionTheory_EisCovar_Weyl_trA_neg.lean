-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisCovar.Weyl.trA_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T15:52:56.326909+00:00
-- url     : https://prove2.me/submissions/cdbc4e16-9263-455e-baa7-6e6804df05b5

import Mathlib
import Definitions.hex_98.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMatrixMul
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_de.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HalfTrAddSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisCovar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisCovar GlobalTheory.CompanionTheory.EisCovar.Weyl
variable {D : D7} {n : ℕ}
theorem solution (a : AE D) : trA (-a) = -trA a := by 
  simp [trA, map_neg]
