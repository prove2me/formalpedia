-- Prove2me | solution 1 for GlobalTheory.T.torsionTranslate_mem_thetaPullbackSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:34:10.915066+00:00
-- url     : https://prove2.me/submissions/58ab5b06-6620-4e93-9acd-3e1717fe21f7

import Mathlib
import Definitions.hex_ae.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslateMemThetaPullbackSpan
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
import Definitions.hex_28.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslateMemThetaPullbackSpanStatement
import Theorems.hex_06.hex_07.Thm_GlobalTheory_TorsionTranslate_translate_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.ThetaConj
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → ∀ (N N' r : ℕ) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E), OnB D b → ∀ F ∈ Tr D (tor0 D cc δ) b, ∀ (t : VC D N N') (m : ℕ), 0 < m → m • t ∈ LaB D (tor0 D cc δ) b → U D (tor0 D cc δ) t F ∈ Tr D (tor0 D cc δ) b := by
  first | exact @GlobalTheory.TorsionTranslate.translate_mem | exact GlobalTheory.TorsionTranslate.translate_mem | (intros; apply GlobalTheory.TorsionTranslate.translate_mem <;> assumption)
end _root_.GlobalTheory.T
