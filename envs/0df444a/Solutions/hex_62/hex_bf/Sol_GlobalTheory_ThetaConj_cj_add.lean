-- Prove2me | solution 1 for GlobalTheory.ThetaConj.cj_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:40:33.711494+00:00
-- url     : https://prove2.me/submissions/efbe2259-b990-45d7-a031-fdc26e761d64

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
theorem _root_.solution {M : IntermediateField ℚ ℂ} (ρ : M →ₐ[ℚ] ℂ) {x y : ℂ} (hx : x ∈ M) (hy : y ∈ M) :
    cj M ρ (x + y) = cj M ρ x + cj M ρ y := by
  rw [cj_mem ρ hx, cj_mem ρ hy, cj_mem ρ (add_mem hx hy), ← map_add]; rfl
end GlobalTheory.ThetaConj
