-- Prove2me | solution 1 for GlobalTheory.ThetaAllChar.isExpChar_of_isCharAF
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:26:30.763291+00:00
-- url     : https://prove2.me/submissions/92641dc3-4879-4b1f-ab1c-60767e2bdb8e

import Mathlib
import Definitions.hex_65.hex_e2.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealDirectionThetaNonzero
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_13.hex_10.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfAeFundamentalDomain
import Definitions.hex_91.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuous
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_ec.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtAndIsTheta
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_ThetaAllChar_exists_std
import Theorems.hex_a7.hex_49.Thm_GlobalTheory_WeilVacMove_exists_log
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology
open GlobalTheory GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7}
theorem solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsCharAF D.host.F ψ) : IsExpChar ψ := by
  obtain ⟨ψ₀, h₀, a, -, ha⟩ := exists_std hψ
  obtain ⟨lam, hl, hlam⟩ := exists_log h₀
  refine ⟨hψ.1, hψ.2.1, lam.comp (AddMonoidHom.mulLeft (algebraMap D.host.F (AF D.host.F) a)),
    hl.comp (continuous_const.mul continuous_id), fun x hx => ?_⟩
  rw [ha, hlam _ (by rw [map_mul, hx, mul_zero])]
  rfl
