-- Prove2me | solution 1 for GlobalTheory.FixNormCls.mem_primeMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:56:08.25383+00:00
-- url     : https://prove2.me/submissions/ef8ada74-b654-40dc-964f-63348eb05a68

import Mathlib
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CountSpanSingletonRingEquiv
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.FixNormCls
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.FixNormCls
theorem _root_.solution (τ : E ≃+* E) (P : HeightOneSpectrum (𝓞 E)) (a : 𝓞 E) :
    a ∈ (primeMap τ P).asIdeal ↔ RingOfIntegers.mapRingEquiv τ.symm a ∈ P.asIdeal :=
  Ideal.mem_comap
end GlobalTheory.FixNormCls
