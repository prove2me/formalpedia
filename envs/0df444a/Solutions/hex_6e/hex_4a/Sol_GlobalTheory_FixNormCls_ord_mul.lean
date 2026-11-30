-- Prove2me | solution 1 for GlobalTheory.FixNormCls.ord_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:56:00.662525+00:00
-- url     : https://prove2.me/submissions/6e4716f8-2ef0-4c0b-8011-1e8eecc25d82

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
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord P (x * y) = ord P x + ord P y := by
  unfold ord
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton]
  exact FractionalIdeal.count_mul E P (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx)
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy)
end GlobalTheory.FixNormCls
