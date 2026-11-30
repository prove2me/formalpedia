-- Prove2me | solution 1 for GlobalTheory.ThetaConj.cj_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:30:19.519589+00:00
-- url     : https://prove2.me/submissions/a2c8470c-c37e-4cca-a6ff-b16a711bba91

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
import Theorems.hex_20.hex_b2.Thm_GlobalTheory_ThetaConj_cj_mem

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
open GlobalTheory GlobalTheory.ThetaConj
namespace GlobalTheory.ThetaConj
theorem _root_.solution {M : IntermediateField ℚ ℂ} (ρ : M →ₐ[ℚ] ℂ) : cj M ρ (-1) = -1 := by
  rw [cj_mem ρ (neg_mem (one_mem M))]
  have : (⟨-1, neg_mem (one_mem M)⟩ : M) = -1 := rfl
  rw [this, map_neg, map_one]
end GlobalTheory.ThetaConj
