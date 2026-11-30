-- Prove2me | solution 1 for GlobalTheory.ConjNorm.useNorm_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:26:58.662739+00:00
-- url     : https://prove2.me/submissions/ab06f57e-ff04-4001-9a73-1c8db975e848

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_fa.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaComplexConjugationCompatibleStatement
import Definitions.hex_bc.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaVacuaConjugatesCmPointsStatement
import Definitions.hex_67.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLatticeStatement
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_29.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslateGaloisRationalityCmPointsStatement
import Definitions.hex_48.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisDataExistsStatement
import Definitions.hex_2e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsHermSesqOf
import Definitions.hex_eb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicDataStatement
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatumStatement
import Definitions.hex_d5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeriodThetaDifferentiableAndSignedTranslateIStatement
import Definitions.hex_17.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthonormalRealBasisComplexCoordinatesStatement
import Definitions.hex_69.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthonormalProductThetaMemThetaSpaceStatement
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanSquareOrthoProductThetaEqProdStatement
import Definitions.hex_6e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSelfDualPairGaloisConjugateHomLatticeStatement
import Definitions.hex_5e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthonormalBasisGaloisMapStatement
import Definitions.hex_f4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanSquareEvenThetaConjugateLatticeStatement
import Definitions.hex_33.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumNormConjCmPointsAllEmbeddings
import Theorems.hex_9c.hex_79.Thm_GlobalTheory_ConjNorm_U_zero
import Theorems.hex_a1.hex_33.Thm_GlobalTheory_ConjNorm_exists_ext
import Theorems.hex_a0.hex_0b.Thm_GlobalTheory_ConjNorm_norm_big
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_4a.hex_13.Thm_GlobalTheory_GalTheta_U_zero
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_1e.hex_f4.Thm_GlobalTheory_ThetaConj_U_zero
import Theorems.hex_42.hex_f8.Thm_GlobalTheory_ThetaConj_exists_ext
import Theorems.hex_00.hex_f7.Thm_PI_LocGlobInclWork_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ConjNorm
namespace GlobalTheory.ConjNorm
theorem _root_.solution : ∀ D : D7, useNorm D := by
  intro D cc δ hc t0 ht N N' L L' hL hL' hN G hG M ρ hD hC t0' ht'
  obtain ⟨M', ρ', hle, hQ, he⟩ := exists_ext M ρ
  have hl : lamConj M ρ (lamOf D cc δ) = lamConj M' ρ' (lamOf D cc δ) := by
    unfold lamConj
    rw [he (g2 (lamOf D cc δ)) hD.2.1, he (g3 (lamOf D cc δ)) hD.2.2]
  have hT : torConj D (tor0 D cc δ) M ρ = torConj D (tor0 D cc δ) M' ρ' := by
    unfold torConj
    congr 1
    funext τ y
    exact (he _ (hD.1 τ y)).symm
  have hf : ∀ F : VC D N N' → ℂ, CoefIn D F M → fnConj D M ρ F = fnConj D M' ρ' F := by
    intro F hF
    funext z
    unfold fnConj
    exact tsum_congr fun α => by rw [he _ (hF α)]
  have hD' : DataIn D (tor0 D cc δ) M' := ⟨fun τ y => hle (hD.1 τ y), hle hD.2.1, hle hD.2.2⟩
  have main : ∀ x, LaQ D (tor0 D cc δ) L L' x → CoefIn D (U D (tor0 D cc δ) x G) M →
      normSq D (torConj D (tor0 D cc δ) M ρ) (La D (torConj D (tor0 D cc δ) M ρ) L L')
          (fnConj D M ρ (U D (tor0 D cc δ) x G)) =
        nrm1Sq (lamConj M ρ (lamOf D cc δ)) (GL3Theta.th0 (lamConj M ρ (lamOf D cc δ)) t0') ^ (fF D * N * N') := by
    intro x hx hCx
    rw [hf _ hCx, hT, hl]
    exact norm_big D cc δ hc t0 ht L L' hL hL' hN G hG M' ρ' hQ hD' (fun α => hle (hC α)) t0' (hl ▸ ht') x hx
      (fun α => hle (hCx α))
  refine ⟨?_, main⟩
  have := main 0 ⟨1, one_pos, by rw [smul_zero]; exact zero_mem _⟩ (by rw [U_zero]; exact hC)
  rwa [U_zero] at this
end GlobalTheory.ConjNorm
