-- Prove2me | solution 1 for GlobalTheory.NormSum.Denom.InCodiff.gal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:11:30.45854+00:00
-- url     : https://prove2.me/submissions/14a57208-5c3a-4204-9dad-e97bfd45305a

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizes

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
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Denom
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.NormSum.Denom
namespace InCodiff
theorem _root_.solution {x : E} (hx : InCodiff x) (σ : E ≃ₐ[ℚ] E) : InCodiff (σ x) := by
  intro y
  obtain ⟨n, hn⟩ := hx ⟨σ.symm y, map_isIntegral_int σ.symm y.isIntegral_coe⟩
  refine ⟨n, hn.trans ?_⟩
  rw [← Algebra.trace_eq_of_algEquiv σ, map_mul]
  congr 2
  exact σ.apply_symm_apply _
end InCodiff
end GlobalTheory.NormSum.Denom
