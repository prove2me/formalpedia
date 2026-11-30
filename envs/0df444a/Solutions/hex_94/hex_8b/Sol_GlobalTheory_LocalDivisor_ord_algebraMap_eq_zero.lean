-- Prove2me | solution 1 for GlobalTheory.LocalDivisor.ord_algebraMap_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:07:33.582457+00:00
-- url     : https://prove2.me/submissions/59a168b0-8c48-4419-9279-7d983da23f47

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
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {r : 𝓞 E} (hr : r ∉ P.asIdeal) :
    ord P (algebraMap (𝓞 E) E r) = 0 := by
  have hr0 : r ≠ 0 := by rintro rfl; exact hr P.asIdeal.zero_mem
  unfold ord
  rw [← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coe E P (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])]
  have hne : Ideal.span {r} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [Nat.cast_eq_zero]
  by_contra hc
  exact hr (Ideal.dvd_span_singleton.1 ((Associates.count_ne_zero_iff_dvd hne P.irreducible).1 hc))
end GlobalTheory.LocalDivisor
