-- Prove2me | solution 1 for GlobalTheory.LocalDivisor.ord_primeMap_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:30:36.296719+00:00
-- url     : https://prove2.me/submissions/50b5d298-4782-464e-ab75-bf0b4e484a74

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdNonnegOfIsIntegral
import Theorems.hex_3f.hex_b8.Thm_GlobalTheory_FixNormCls_ord_primeMap
import Theorems.hex_23.hex_4e.Thm_GlobalTheory_FixNormCls_primeMap_primeMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FixNormCls
open scoped Classical nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.LocalDivisor
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.LocalDivisor
theorem _root_.solution (τ : E ≃+* E) (hτ : ∀ x, τ (τ x) = x) (P : HeightOneSpectrum (𝓞 E))
    (a : E) : ord P (τ a) = ord (primeMap τ P) a := by
  have := ord_primeMap τ (primeMap τ P) a
  rwa [primeMap_primeMap τ hτ] at this
end GlobalTheory.LocalDivisor
