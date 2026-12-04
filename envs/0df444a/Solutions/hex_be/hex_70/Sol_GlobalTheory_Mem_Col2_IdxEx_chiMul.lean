-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.IdxEx.chiMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:04:32.477661+00:00
-- url     : https://prove2.me/submissions/c5f70caa-254b-41cf-9620-58e355499b47

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_52.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsNormalFormLattice
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormCoordinates
import Definitions.hex_91.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightedBoxSumAtPrimeEqOfBoundedSchwartz
import Definitions.hex_e6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingBoundedIntegral
import Definitions.hex_78.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentRadicalsActAffineUnfoldingSpaces
import Definitions.hex_e7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingAffineSpaceMemIffIntrinsic
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ParahoricLeIntegralGl
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_0a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleRepresentativesFiniteLevelCosetsStatement
import Definitions.hex_4d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeNormalFormModuloUnipotentSemidirectStatement
import Definitions.hex_aa.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLatticeNormalFormOfBetweenStatement
import Definitions.hex_51.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnLevelAtTwistPrimeStatement
import Definitions.hex_1e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnSymmetricLevelAtTypePrimeStatement
import Definitions.hex_46.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeOneAddPrimeSmulEqOneStatement
import Definitions.hex_85.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepDatumBoundedAtTypePrimeStatement
import Definitions.hex_ed.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineEigenvalueEqOneOfBoxSumNeZeroStatement
import Definitions.hex_a9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnfoldingCharArgMulLeftUnipotentStatement
import Definitions.hex_d7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneDetEqOneStatement
import Definitions.hex_de.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupModTypePrimeStatement
import Definitions.hex_53.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelGroupReductionStepZeroTypePrimeStatement
import Definitions.hex_db.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharacterStepZeroTypePrimeStatement
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelStepZeroAtTwistPrimeFullStatement
import Definitions.hex_15.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProjConjLevelLeIntegralGLAtTypePrimeStatement
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeNormalFormViaMatrixStatement
import Definitions.hex_09.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemVGsOfMemQE
import Theorems.hex_5d.hex_c5.Thm_GlobalTheory_Mem_Col2_IdxEx_psi_mul_neg
import Theorems.hex_e3.hex_03.Thm_GlobalTheory_Mem_Col2_IdxEx_charTo
import Theorems.hex_45.hex_0f.Thm_GlobalTheory_Mem_Col2_IdxEx_conj_mem
import Theorems.hex_87.hex_37.Thm_GlobalTheory_Mem_Col2_IdxEx_intAt_n1Arg_of_mem
import Theorems.hex_84.hex_47.Thm_GlobalTheory_Mem_Col2_IdxEx_lamRow_mul
import Theorems.hex_56.hex_b8.Thm_GlobalTheory_Mem_Col2_IdxEx_lamRow_one
import Theorems.hex_35.hex_5a.Thm_GlobalTheory_LastSteps_psi_add
import Theorems.hex_1c.hex_35.Thm_GlobalTheory_QNormal_unipotentCharacterArgument_mul_stabilizer
import Theorems.hex_73.hex_fa.Thm_GlobalTheory_SymLevelMul_lamRow_mul
import Theorems.hex_b4.hex_ed.Thm_GlobalTheory_TwistRowMul_lamRow_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.IdxEx
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal
open GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance (DegOneUnram)
open GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm (NF)
open GlobalTheory.Proof.NormalFormAtPrime
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {P : rowSG Pr sel mu}
namespace GlobalTheory.Mem.Col2.IdxEx
theorem _root_.solution (hc : cst.Ok) (hs : cst.sharp = true) (hD : P.1 ∉ Pr.vGs → 2 * (R.m - 1) + 1 ≤ cst.D P) {j : ℕ} (hj : j < R.m)
    {h : AutY X R j} (hh : admitted Pr j P.1 h) : ChiMul Ch sel mu cst j P h := by
  refine ⟨fun r hr => mul_ne_zero (inv_ne_zero ?_) ?_, fun r hr r' hr' => ?_⟩
  · exact left_ne_zero_of_mul ((psi_mul_neg (charTo hc P) (intAt_n1Arg_of_mem hc hD hj hh hr)).trans_ne one_ne_zero)
  · have := lamRow_mul (Ch := Ch) hs hj (conj_mem hr) (inv_mem (conj_mem hr))
    rw [mul_inv_cancel, lamRow_one hj] at this
    exact left_ne_zero_of_mul (this.symm.trans_ne one_ne_zero)
  · unfold chiInv
    rw [unipotentCharacterArgument_mul_stabilizer hr.1.1 hr'.1.1, hc.psi_add P _ _ (intAt_n1Arg_of_mem hc hD hj hh hr) (intAt_n1Arg_of_mem hc hD hj hh hr'),
      show h⁻¹ * (r * r') * h = (h⁻¹ * r * h) * (h⁻¹ * r' * h) by group, lamRow_mul hs hj (conj_mem hr) (conj_mem hr')]
    ring
end GlobalTheory.Mem.Col2.IdxEx
