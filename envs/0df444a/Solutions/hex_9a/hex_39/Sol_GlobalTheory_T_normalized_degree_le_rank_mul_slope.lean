-- Prove2me | solution 1 for GlobalTheory.T.normalized_degree_le_rank_mul_slope
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:17:02.173924+00:00
-- url     : https://prove2.me/submissions/a8cc0afe-4c14-40b0-ac8d-1a24b7c140c6

import Mathlib
import Definitions.hex_8d.hex_27.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeLeRankMulSlope
import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_74.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeLeRankMulSlopeStatement
import Theorems.hex_73.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_DegSlope_normDegree_le_rank_mul_of_slopeMax_le
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (E : HermitianBundle.{0} K) (μ : ℝ), E.slopeMax ≤ (μ : EReal) → ∀ F : Submodule (𝓞 K) E.carrier, E.normDegree F ≤ E.rank F * μ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.DegSlope.normDegree_le_rank_mul_of_slopeMax_le | exact GlobalTheory.CompanionTheory.Ar.DegSlope.normDegree_le_rank_mul_of_slopeMax_le | (intros; apply GlobalTheory.CompanionTheory.Ar.DegSlope.normDegree_le_rank_mul_of_slopeMax_le <;> assumption)
end _root_.GlobalTheory.T
