-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LowerAny.sum_weight_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:31:33.957492+00:00
-- url     : https://prove2.me/submissions/e73edfe1-a131-40b1-a3fb-fcf075b40a47

import Mathlib
import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_96.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormDegreeStepZero
import Definitions.hex_74.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeLeRankMulSlopeStatement
import Definitions.hex_a2.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightedFlagDegreeLowerBound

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LowerAny
namespace GlobalTheory.CompanionTheory.Ar.LowerAny
theorem _root_.solution {n : ℕ} (a d : Fin n → ℝ) (M : ℝ) (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, d i ≤ M) :
    -((∑ i, a i) * M) ≤ ∑ i, a i * (-d i) := by
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [mul_le_mul_of_nonneg_left (hd i) (ha i)]
end GlobalTheory.CompanionTheory.Ar.LowerAny
