-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThTot.OneRow.incA_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T06:08:41.275586+00:00
-- url     : https://prove2.me/submissions/0731618c-5598-4852-98ff-56c96d99dfbc

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_ec.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtAndIsTheta
import Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HypsSatisfiable
import Definitions.hex_3c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ShiftedAdditiveCharacterArchimedeanParameters
import Definitions.hex_a9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianIsSchwartzFunction
import Definitions.hex_16.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneThetaTotal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CompanionTheory.ThTot
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTot GlobalTheory.CompanionTheory.ThTot.OneRow
variable {D : D7}
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.CompanionTheory.ThTot.OneRow
theorem _root_.solution (c : D.host.F) :
    incA D (algebraMap D.host.F D.host.E c) = (algebraMap D.host.F (AF D.host.F) c) • (1 : AE D) := by
  show (1 : AF D.host.F) ⊗ₜ[D.host.F] (algebraMap D.host.F D.host.E c) =
    (algebraMap D.host.F (AF D.host.F) c) • ((1 : AF D.host.F) ⊗ₜ[D.host.F] (1 : D.host.E))
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
end GlobalTheory.CompanionTheory.ThTot.OneRow
