-- Prove2me | solution 1 for GlobalTheory.ThetaAllChar.exists_theta_zero_ne
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:55:38.104271+00:00
-- url     : https://prove2.me/submissions/0ef1e80d-50e5-40e1-a14c-ccf84f04f826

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
import Theorems.hex_5c.hex_31.Thm_GlobalTheory_Mem_ThetaNonzero_exists_thetaO_ne_zero
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_ThetaAllChar_exists_std
import Theorems.hex_0c.hex_3b.Thm_GlobalTheory_ThetaAllChar_exists_zero_ne
import Theorems.hex_be.hex_71.Thm_GlobalTheory_ThetaAllChar_isExpChar_of_isCharAF
import Theorems.hex_f0.hex_50.Thm_GlobalTheory_ThetaAllChar_isTheta_mul
import Theorems.hex_e1.hex_8a.Thm_GlobalTheory_ThetaAllChar_isTheta_scale
import Theorems.hex_bb.hex_55.Thm_GlobalTheory_ThetaAllChar_isTheta_star
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
variable {ψ ψ' : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem solution (hψ : IsCharAF D.host.F ψ) (S T : HSp D) : ∃ g, IsThetaFunO ψ S T g ∧ g 0 ≠ 0 := by
  obtain ⟨ψ₀, h₀, a, -, ha⟩ := exists_std hψ
  obtain ⟨f₀, hf₀, hne⟩ := GlobalTheory.Mem.ThetaNonzero.exists_thetaO_ne_zero h₀ S T
  obtain ⟨f, hf, h0⟩ := exists_zero_ne (isExpChar_of_isCharAF h₀.1) hf₀ hne
  have h := isTheta_mul (isTheta_scale ((a + 1) / 2) hf)
    (isTheta_star (fun x => by rw [AddChar.mulShift_apply]; exact h₀.1.2.1 _) (isTheta_scale ((a - 1) / 2) hf))
  have e : ψ₀.mulShift (algebraMap D.host.F (AF D.host.F) ((a + 1) / 2 * ((a + 1) / 2))) *
      (ψ₀.mulShift (algebraMap D.host.F (AF D.host.F) ((a - 1) / 2 * ((a - 1) / 2))))⁻¹ = ψ := by
    ext x
    rw [AddChar.mul_apply, AddChar.inv_apply, AddChar.mulShift_apply, AddChar.mulShift_apply,
      ← AddChar.map_add_eq_mul, ha, mul_neg, ← sub_eq_add_neg, ← sub_mul, ← map_sub]
    congr 3
    ring
  rw [e] at h
  refine ⟨_, h, ?_⟩
  simp only [Pi.mul_apply, Pi.star_apply, smul_zero]
  exact mul_ne_zero h0 (star_ne_zero.2 h0)
