-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SigL.mat_right_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:47:54.458533+00:00
-- url     : https://prove2.me/submissions/f2e63884-ee4b-443b-b243-ab4d3f560964

import Mathlib
import Definitions.hex_de.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSetBox
import Definitions.hex_27.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorIdeleAbsDetUnitaryAdelicEqOne
import Definitions.hex_dc.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddHaarCharLeftRightMatrixMulAdeleTensor
import Definitions.hex_5b.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRight
import Theorems.hex_51.hex_8c.Thm_GlobalTheory_CompanionTheory_SigL_mat_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Em
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SigL
namespace GlobalTheory.CompanionTheory.SigL
theorem _root_.solution {R : Type} [Ring R] {a b : ℕ} (M : Matrix (Fin b) (Fin b) R) (x : Matrix (Fin a) (Fin b) R)
    (i : Fin a) (j : Fin b) : (x * M) i j = x i j + ∑ k, x i k * (M - 1) k j := by
  rw [mat_right, Matrix.add_apply, Matrix.mul_apply]
end GlobalTheory.CompanionTheory.SigL
