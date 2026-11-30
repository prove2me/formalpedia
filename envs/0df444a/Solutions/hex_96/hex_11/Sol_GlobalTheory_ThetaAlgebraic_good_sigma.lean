-- Prove2me | solution 1 for GlobalTheory.ThetaAlgebraic.good_sigma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:56:14.60211+00:00
-- url     : https://prove2.me/submissions/acdbfa71-dda7-4f4a-9186-273d3881e382

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatumStatement
import Definitions.hex_d7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrtStatement
import Definitions.hex_03.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeCovolumePosAndSelfDualStatement
import Definitions.hex_c0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermitianPairingRationalValuesStatement
import Definitions.hex_9c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugateStatement
import Definitions.hex_d3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTaylorCoeffsAlgebraicAtComplexMultiplicatio
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_08.hex_2f.Thm_GlobalTheory_ThetaAlgebraic_hom_mem
import Theorems.hex_37.hex_03.Thm_GlobalTheory_ThetaAlgebraic_sqL_apply
import Theorems.hex_21.hex_c6.Thm_GlobalTheory_ThetaAlgebraic_exists_coords
import Theorems.hex_55.hex_b6.Thm_GlobalTheory_ThetaAlgebraic_U_pullB
import Theorems.hex_73.hex_fb.Thm_GlobalTheory_ThetaAlgebraic_exists_pair
import Theorems.hex_f5.hex_d5.Thm_GlobalTheory_ThetaAlgebraic_differentiable_U1
import Theorems.hex_01.hex_6f.Thm_GlobalTheory_ThetaAlgebraic_iteratedDeriv_mem
import Theorems.hex_50.hex_f6.Thm_Formalism_DivisionValues_StepBAux_exists_coords
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_cf.hex_55.Thm_GlobalTheory_JetConj_differentiable_U1
import Theorems.hex_3f.hex_94.Thm_GlobalTheory_OddTheta_canonicalSigma_spec
import Theorems.hex_37.hex_c7.Thm_GlobalTheory_OddTheta_sgStar_eq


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
noncomputable section
open GlobalTheory GlobalTheory.ThetaAlgebraic
variable {D : D7} {N N' : ℕ}
variable (cc : Ideal (𝓞 D.host.K)) (δ : ℂ)
variable {r : ℕ} {b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
variable {cc δ}
namespace GlobalTheory.ThetaAlgebraic
theorem _root_.solution (hG : admG1 D) (hU : use1 D) (hC : Crv D cc δ) (hb : OnB D b) :
    Good cc δ b (pullB D (tor0 D cc δ) b (sgStar (lamOf D cc δ))) := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := exists_coords cc δ hx
  obtain ⟨P, hP⟩ := exists_pair cc δ hG hC
  have hs : Differentiable ℂ (sgStar (lamOf D cc δ)) := by
    rw [GlobalTheory.OddTheta.sgStar_eq P _ hP]
    exact (GlobalTheory.OddTheta.canonicalSigma_spec P _ hP).1
  rw [show U D (tor0 D cc δ) _ _ = _ from funext (U_pullB cc δ hG hb c _)]
  refine Gen.prod _ _ fun j _ => ?_
  refine Gen.lin _ (differentiable_U1 _ _ hs) (iteratedDeriv_mem ((hU cc δ hC).1 _ (hc j)))
    (sqL (embV D (tor0 D cc δ) (b j))) fun k => ?_
  rw [sqL_apply, sq]
  refine sum_mem fun τ _ => sum_mem fun i _ => sum_mem fun i' _ => mul_mem ?_ ?_
  · unfold coordV
    split_ifs
    exacts [one_mem _, zero_mem _]
  · exact hom_mem ((starRingEnd ℂ).comp (embT D τ)) _
end GlobalTheory.ThetaAlgebraic
