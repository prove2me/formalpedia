-- Prove2me | solution 1 for GlobalTheory.LocalDivisor.ord_nonneg_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:07:54.912609+00:00
-- url     : https://prove2.me/submissions/31a11c82-5cc9-4d87-9490-812b15aadf93

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdNonnegOfIsIntegral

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
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {y : E} (hy : IsIntegral ℤ y) :
    0 ≤ ord P y := by
  unfold ord
  have : y = algebraMap (𝓞 E) E (IsIntegralClosure.mk' (𝓞 E) y hy) :=
    (IsIntegralClosure.algebraMap_mk' (𝓞 E) y hy).symm
  rw [this, ← FractionalIdeal.coeIdeal_span_singleton]
  exact FractionalIdeal.count_coe_nonneg _ _ _
end GlobalTheory.LocalDivisor
