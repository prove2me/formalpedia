-- Prove2me | solution 1 for GlobalTheory.ThetaAlgebraic.smul_embV_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:31:35.698163+00:00
-- url     : https://prove2.me/submissions/3f6c33d3-f041-4c14-977a-60ef6674442f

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
import Theorems.hex_ca.hex_ef.Thm_GlobalTheory_ThetaAlgebraic_embV_smul
import Theorems.hex_ad.hex_c6.Thm_GlobalTheory_ThetaAlgebraic_embV_sum
import Theorems.hex_9c.hex_e5.Thm_GlobalTheory_ThetaAlgebraic_rationalLatticePoint_mul_imagQuadratic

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
namespace GlobalTheory.ThetaAlgebraic
theorem _root_.solution (hG : admG1 D) (hb : OnB D b) {w : ℂ} (hw : InRationalLattice (lamOf D cc δ) w)
    (A : Matrix (Fin N') (Fin N) D.host.E) :
    w • embV D (tor0 D cc δ) A ∈ sat (LaB D (tor0 D cc δ) b) := by
  have hA : A ∈ Submodule.span D.host.K (Set.range b) := by rw [hb.2]; trivial
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hA
  rw [embV_sum, Finset.smul_sum]
  refine sum_mem fun j _ => ?_
  rw [embV_smul cc δ hG, smul_smul]
  obtain ⟨m, hm, h⟩ := rationalLatticePoint_mul_imagQuadratic cc δ (a j) hw
  refine ⟨m, hm, AddSubgroup.subset_closure ⟨_, h, j, ?_⟩⟩
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
end GlobalTheory.ThetaAlgebraic
