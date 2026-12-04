-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.IdxEx.integrand_funBdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:59:54.364894+00:00
-- url     : https://prove2.me/submissions/20c3b704-c35a-43e8-9fbd-bd06214088fb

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
import Theorems.hex_2b.hex_e1.Thm_GlobalTheory_Mem_LevFin_intAt_neg
import Theorems.hex_f5.hex_36.Thm_GlobalTheory_Proof_NormalFormAtPrime_intAt_pow_mul
import Theorems.hex_5b.hex_65.Thm_GlobalTheory_Proof_localUnfoldingIntegrand_boundedSchwartz_chArg_add
import Theorems.hex_73.hex_d2.Thm_GlobalTheory_Proof_localUnfoldingIntegrand_boundedSchwartz_chArg_smul
import Theorems.hex_1d.hex_02.Thm_GlobalTheory_Proof_localUnfoldingIntegrand_boundedSchwartz_intAt_chArg
import Theorems.hex_9d.hex_b1.Thm_GlobalTheory_Proof_localUnfoldingIntegrand_boundedSchwartz_intHom_freeMap
import Theorems.hex_7c.hex_d7.Thm_GlobalTheory_Proof_localUnfoldingIntegrand_boundedSchwartz_periodXX1_add_smul
import Theorems.hex_02.hex_94.Thm_GlobalTheory_Proof_unfolding_bounded_integral_chArg_add
import Theorems.hex_b5.hex_ef.Thm_GlobalTheory_QNormal_intAt_chArg
import Theorems.hex_2d.hex_df.Thm_GlobalTheory_QNormal_intHom_iff
import Theorems.hex_81.hex_ba.Thm_GlobalTheory_QNormal_linearMap_unfolding_apply_single
import Theorems.hex_b7.hex_85.Thm_GlobalTheory_T_localUnfoldingIntegrand_boundedSchwartz
import Theorems.hex_63.hex_90.Thm_GlobalTheory_TopStep_intAt_neg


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
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K] {P : HeightOneSpectrum (𝓞 E)}
open GlobalTheory.Proof.localUnfoldingIntegrand_boundedSchwartz
namespace GlobalTheory.Mem.Col2.IdxEx
theorem _root_.solution {n' c' n c : ℕ} {psi : E → K} {D N : ℕ} {Psi : Loc.SF E K (n' + c') (n + c)}
    (hpsi : CharTo P D psi) (hPsi : HomBdd P N Psi) (hch : ∀ x, Psi x ≠ 0 → IntAt P ((qOf P : E) ^ D * Loc.chArg x))
    (xj : (Fin n' → E) →ₗ[E] (Fin n → E)) : FunBdd P N (integrand psi Psi xj) := by
  refine ⟨fun t ht i => ?_, fun t u hu => ?_⟩
  · obtain ⟨⟨l, s⟩, hf⟩ := i
    have h := (intHom_iff _).1 (hPsi.1 _ (left_ne_zero_of_mul ht)) s l
    rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, linearMap_unfolding_apply_single, dif_pos hf] at h
    exact h
  · unfold integrand
    rw [periodXX1_add_smul, hPsi.2 _ _ (intHom_freeMap hu)]
    by_cases h0 : Psi (Loc.xx1 xj t) = 0
    · rw [h0, zero_mul, zero_mul]
    · have hb : IntAt P (-((qOf P : E) ^ N * Loc.chArg (freeMap u))) :=
        IndefiniteRowSideFullHecke.SourceLatticeInvariance.intAt_neg (intAt_pow_mul N (GlobalTheory.Proof.localUnfoldingIntegrand_boundedSchwartz.intAt_chArg (intHom_freeMap hu)))
      have ha : IntAt P ((qOf P : E) ^ D * -Loc.chArg (Loc.xx1 xj t)) := by
        rw [mul_neg]
        exact IndefiniteRowSideFullHecke.SourceLatticeInvariance.intAt_neg (hch _ h0)
      rw [chArg_add, chArg_smul, neg_add, hpsi.1 _ _ ha (intAt_pow_mul D hb), hpsi.2 _ hb, mul_one]
end GlobalTheory.Mem.Col2.IdxEx
