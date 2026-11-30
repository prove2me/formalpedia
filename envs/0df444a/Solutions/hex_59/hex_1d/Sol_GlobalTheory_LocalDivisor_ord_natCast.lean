-- Prove2me | solution 1 for GlobalTheory.LocalDivisor.ord_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:33:41.645056+00:00
-- url     : https://prove2.me/submissions/dc058bc3-ad99-46fc-94af-d2eab65305cc

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdNonnegOfIsIntegral
import Theorems.hex_f4.hex_a7.Thm_GlobalTheory_LocalDivisor_ord_natCast_coprime
import Theorems.hex_ab.hex_78.Thm_GlobalTheory_LocalDivisor_ord_pow
import Theorems.hex_6e.hex_4a.Thm_GlobalTheory_FixNormCls_ord_mul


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
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hP : (ℓ : 𝓞 E) ∈ P.asIdeal) {n : ℕ} (hn : n ≠ 0) :
    ord P (n : E) = padicValNat ℓ n * ord P (ℓ : E) := by
  haveI := Fact.mk hℓ
  obtain ⟨m, hm⟩ := pow_padicValNat_dvd (p := ℓ) (n := n)
  have hmd : ¬ ℓ ∣ m := fun h =>
    (pow_succ_padicValNat_not_dvd (p := ℓ) hn) (by conv_rhs => rw [hm]
                                                   rw [pow_succ]; exact mul_dvd_mul_left _ h)
  have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm; exact hn hm
  have hl0 : (ℓ : E) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne_zero
  conv_lhs => rw [hm, Nat.cast_mul, Nat.cast_pow]
  rw [ord_mul P (pow_ne_zero _ hl0) (Nat.cast_ne_zero.2 hm0), ord_pow P hl0,
    ord_natCast_coprime P hℓ hP hmd, add_zero]
end GlobalTheory.LocalDivisor
