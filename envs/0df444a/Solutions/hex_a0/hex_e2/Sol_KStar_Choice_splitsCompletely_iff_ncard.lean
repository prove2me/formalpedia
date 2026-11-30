-- Prove2me | solution 1 for KStar.Choice.splitsCompletely_iff_ncard
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:45:39.482324+00:00
-- url     : https://prove2.me/submissions/a72c6e2a-353b-4ba3-8f4d-43b9a4a57eac

import Mathlib
import Definitions.hex_1a.hex_95.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_SplitDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField
namespace KStar.Choice
private theorem span_isPrime {p : ℕ} (hp : p.Prime) : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp)
private theorem primesOver_finite (E : Type*) [Field E] [NumberField E] {p : ℕ} (hp : p.Prime) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E)).Finite := by
  have := span_isPrime hp
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    Ideal.IsPrime.isMaximal this (by simpa using hp.ne_zero)
  exact IsDedekindDomain.primesOver_finite _ _
private theorem sum_ef (E : Type*) [Field E] [NumberField E] {p : ℕ} (hp : p.Prime)
    [Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E))] :
    ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 E), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ =
      Module.finrank ℚ E := by
  have := span_isPrime hp
  rw [Ideal.sum_ramification_inertia_eq_finrank, RingOfIntegers.rank]
private theorem one_le_ef (E : Type*) [Field E] [NumberField E] {p : ℕ}
    (q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 E)) :
    1 ≤ q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
  have := q.2.1
  exact Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)
private theorem ncard_eq_sum (E : Type*) [Field E] [NumberField E] {p : ℕ}
    [Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E))] :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E)).ncard =
      ∑ _q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 E), 1 := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  simp
end KStar.Choice
end

set_option autoImplicit false
open NumberField
open KStar KStar.Choice
namespace KStar.Choice
theorem _root_.solution (E : Type*) [Field E] [NumberField E] {p : ℕ} (hp : p.Prime) :
    SplitsCompletely E p ↔
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E)).ncard = Module.finrank ℚ E := by
  have := (primesOver_finite E hp).fintype
  rw [ncard_eq_sum, ← sum_ef E hp, Finset.sum_eq_sum_iff_of_le fun q _ => one_le_ef E q]
  constructor
  · intro h q _
    obtain ⟨h1, h2⟩ := h q.1 q.2.1 q.2.2
    rw [h1, h2]
  · intro h P h1 h2
    have := h ⟨P, h1, h2⟩ (Finset.mem_univ _)
    exact ⟨Nat.eq_one_of_mul_eq_one_right this.symm, Nat.eq_one_of_mul_eq_one_left this.symm⟩
end KStar.Choice
