-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PtBoundary.saturated_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:03:33.663163+00:00
-- url     : https://prove2.me/submissions/4533f4ce-e165-4546-af3a-7a028e8d4f9b

import Mathlib
import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_8c.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PExactSequence
import Definitions.hex_ed.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeExact
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_c9.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SlopeBoundComparableMetricStatement
import Definitions.hex_c7.hex_41.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeFullRankSublatticeStatement
import Definitions.hex_2d.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeBoundedMapStatement
import Definitions.hex_f5.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HermitianBundleQuotientDegreeBound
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PtBoundary
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.Ar.PtBoundary
theorem _root_.solution (E E' : HermitianBundle.{0} K) (q : E.carrier →ₗ[𝓞 K] E'.carrier) :
    E.Saturated (LinearMap.ker q) := by
  intro a x ha hx
  rw [LinearMap.mem_ker, map_smul] at hx
  rw [LinearMap.mem_ker]
  have : Module.IsTorsionFree (𝓞 K) E'.carrier := inferInstance
  exact (smul_eq_zero.mp hx).resolve_left ha
end GlobalTheory.CompanionTheory.Ar.PtBoundary
