-- Prove2me | solution 1 for GlobalTheory.LocalDivisor.ord_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:16:15.045644+00:00
-- url     : https://prove2.me/submissions/d1c56ce4-29a6-4c82-9837-23058056b8ff

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdNonnegOfIsIntegral
import Theorems.hex_94.hex_8b.Thm_GlobalTheory_LocalDivisor_ord_algebraMap_eq_zero
import Theorems.hex_80.hex_05.Thm_GlobalTheory_FixNormCls_ord_div
import Theorems.hex_94.hex_30.Thm_GlobalTheory_FixNormCls_ord_zero
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk



set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FixNormCls
open scoped Classical nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.LocalDivisor
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.LocalDivisor
theorem _root_.solution (x : E) : {P : HeightOneSpectrum (𝓞 E) | ord P x ≠ 0}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [ord_zero]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  have hab : a * b ≠ 0 := mul_ne_zero ha0 hb0
  refine (Ideal.finite_factors (I := Ideal.span {a * b}) (by simpa using hab)).subset fun P hP => ?_
  simp only [Set.mem_setOf_eq] at hP ⊢
  rw [Ideal.dvd_span_singleton]
  by_contra hn
  apply hP
  have haP : a ∉ P.asIdeal := fun h => hn (P.asIdeal.mul_mem_right _ h)
  have hbP : b ∉ P.asIdeal := fun h => hn (P.asIdeal.mul_mem_left _ h)
  have inj := IsFractionRing.injective (𝓞 E) E
  rw [ord_div P ((map_ne_zero_iff _ inj).2 ha0) ((map_ne_zero_iff _ inj).2 hb0),
    ord_algebraMap_eq_zero P haP, ord_algebraMap_eq_zero P hbP, sub_zero]
end GlobalTheory.LocalDivisor
