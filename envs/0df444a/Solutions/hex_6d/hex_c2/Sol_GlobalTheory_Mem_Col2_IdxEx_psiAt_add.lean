-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.IdxEx.psiAt_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:04:03.137222+00:00
-- url     : https://prove2.me/submissions/01fa9997-3a34-4308-b692-9ff97eac12a3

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
import Theorems.hex_b0.hex_2d.Thm_GlobalTheory_Mem_Col2_IdxEx_homBdd_mono
import Theorems.hex_ce.hex_0b.Thm_GlobalTheory_Mem_Col2_IdxEx_intHom_joinCol
import Theorems.hex_59.hex_36.Thm_GlobalTheory_LastSteps_joinCol_add
import Theorems.hex_ad.hex_76.Thm_GlobalTheory_Proof_NormalFormAtPrime_qOf_ne_zero
import Theorems.hex_f3.hex_ae.Thm_GlobalTheory_TopStep_qOf_ne_zero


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
variable {X : Fields} {Pr : Primes X} {R : Ranks}
variable {Ch : Chars X Pr R.m} {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
namespace GlobalTheory.Mem.Col2.IdxEx
theorem _root_.solution {m2 : ℕ} {P : rowSG Pr sel mu} {hal : AutY X R m2} {N B : ℕ} (hB : N ≤ B)
    (H : HomBdd P.1 N (omPhi Ch sel mu cst m2 P hal 1)) (x₀ z : HomE X.E (R.N m2) (R.N (m2 + 1))) (y l : Sp X.E (R.N (m2 + 1)))
    (hz : IntHom P.1 (((qOf P.1 : X.E) ^ B)⁻¹ • z)) (hl : IntV P.1 (((qOf P.1 : X.E) ^ B)⁻¹ • l)) :
    PsiAt Ch sel mu cst m2 P hal (x₀ + z) (y + l) = PsiAt Ch sel mu cst m2 P hal x₀ y := by
  have hq := pow_ne_zero B (qOf_ne_zero P.1)
  have := (homBdd_mono hB H).2 (joinCol x₀ y) _ (intHom_joinCol hz hl)
  rw [← LastSteps.joinCol_add, smul_inv_smul₀ hq, smul_inv_smul₀ hq] at this
  exact this
end GlobalTheory.Mem.Col2.IdxEx
