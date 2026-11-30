-- Prove2me | solution 1 for GlobalTheory.NormSum.Denom.InCodiff.mul_different
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:11:32.817143+00:00
-- url     : https://prove2.me/submissions/75648960-6a78-4294-8b14-db70fb4c4c17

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
theorem _root_.solution {x : E} (hx : InCodiff x) {a : 𝓞 E}
    (ha : a ∈ differentIdeal ℤ (𝓞 E)) : IsIntegral ℤ ((a : E) * x) := by
  have h1 : (a : E) ∈ IsLocalization.coeSubmodule E (differentIdeal ℤ (𝓞 E)) :=
    (IsLocalization.mem_coeSubmodule E _).2 ⟨a, ha, rfl⟩
  rw [coeSubmodule_differentIdeal ℤ ℚ, Submodule.mem_div_iff_forall_mul_mem] at h1
  have h2 : x ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 E) E) := by
    rw [Submodule.mem_traceDual]
    intro b hb
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hb
    obtain ⟨n, hn⟩ := hx y
    exact ⟨n, hn⟩
  obtain ⟨z, hz⟩ := Submodule.mem_one.1 (h1 x h2)
  rw [← hz]
  exact z.isIntegral_coe
end InCodiff
end GlobalTheory.NormSum.Denom
