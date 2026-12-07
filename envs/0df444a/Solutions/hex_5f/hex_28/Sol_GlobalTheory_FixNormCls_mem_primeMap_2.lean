-- Prove2me | solution 2 for GlobalTheory.FixNormCls.mem_primeMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:54:36.93288+00:00
-- url     : https://prove2.me/submissions/b411d76e-7231-4dd7-8041-15c0fb8ab864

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
theorem solution (τ : E ≃+* E) (P : HeightOneSpectrum (𝓞 E)) (a : 𝓞 E) :
    a ∈ (primeMap τ P).asIdeal ↔ RingOfIntegers.mapRingEquiv τ.symm a ∈ P.asIdeal := by 
  exact Iff.rfl
