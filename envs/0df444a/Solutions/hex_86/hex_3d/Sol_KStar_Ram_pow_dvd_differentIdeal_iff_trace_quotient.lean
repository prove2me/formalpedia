-- Prove2me | solution 1 for KStar.Ram.pow_dvd_differentIdeal_iff_trace_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:15:38.412209+00:00
-- url     : https://prove2.me/submissions/a38c17c6-eb21-4df8-9c15-dd3d1e149c3e

import Mathlib
import Definitions.hex_c1.hex_91.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_LocDiffY
import Theorems.hex_cc.hex_4b.Thm_KStar_Ram_dvd_differentIdeal_iff_trace
import Theorems.hex_87.hex_e6.Thm_KStar_Ram_mk_trace_eq_trace_quotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.Ram
section Helpers
open nonZeroDivisors Module
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
end Helpers
section
variable {A B : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [CommRing B]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B] [CharZero A]
omit [IsPrincipalIdealRing A] [Module.Finite A B] [CharZero A] in
private theorem locDiffY_span_ne {p : A} (hp : p ≠ 0) :
    (Ideal.span {p}).map (algebraMap A B) ≠ ⊥ := by
  rw [ne_eq, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective A B)]
  simpa using hp
omit [IsPrincipalIdealRing A] [Module.Finite A B] [CharZero A] in
private theorem locDiffY_P_ne {p : A} (hp : p ≠ 0) (P : Ideal B) [P.LiesOver (Ideal.span {p})] :
    P ≠ ⊥ :=
  ne_bot_of_le_ne_bot (locDiffY_span_ne hp)
    (Ideal.map_le_of_le_comap (P.over_def (Ideal.span {p})).le)
omit [IsPrincipalIdealRing A] [Module.Finite A B] [CharZero A] in
private theorem locDiffY_decomp {p : A} (hp : p ≠ 0) (P : Ideal B) [P.IsPrime]
    [P.LiesOver (Ideal.span {p})] (n : ℕ) :
    ∃ Q : Ideal B, IsCoprime P Q ∧
      P ^ (n * P.ramificationIdx A) * Q = Ideal.span {algebraMap A B (p ^ n)} := by
  have : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance (locDiffY_P_ne hp P)
  obtain ⟨Q, h₁, h₂⟩ := Ideal.eq_prime_pow_mul_coprime (locDiffY_span_ne (B := B) hp) P
  rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count _ _
    (locDiffY_span_ne hp)] at h₂
  refine ⟨Q ^ n, (Ideal.isCoprime_iff_sup_eq.mpr h₁).pow_right, ?_⟩
  rw [mul_comm n, pow_mul, ← mul_pow, ← h₂, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_pow, map_pow]
end
end KStar.Ram
end

set_option autoImplicit false
open KStar KStar.Ram
variable {A B : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [CommRing B]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B] [CharZero A]
namespace KStar.Ram
theorem _root_.solution {p : A} (hp : Prime p) (P : Ideal B) [P.IsPrime]
    [P.LiesOver (Ideal.span {p})] {n k : ℕ} (hk : k ≤ n * P.ramificationIdx A)
    [Algebra (A ⧸ Ideal.span {p ^ n}) (B ⧸ P ^ (n * P.ramificationIdx A))]
    [IsScalarTower A (A ⧸ Ideal.span {p ^ n}) (B ⧸ P ^ (n * P.ramificationIdx A))] :
    P ^ k ∣ differentIdeal A B ↔ ∀ x ∈ P ^ (n * P.ramificationIdx A - k),
      Algebra.trace (A ⧸ Ideal.span {p ^ n}) (B ⧸ P ^ (n * P.ramificationIdx A))
        (Ideal.Quotient.mk _ x) = 0 := by
  obtain ⟨Q, hc, hQ⟩ := locDiffY_decomp hp.ne_zero P n
  have hc' : IsCoprime (P ^ (n * P.ramificationIdx A)) Q := hc.pow_left
  rw [dvd_differentIdeal_iff_trace (a := p ^ n) (pow_ne_zero _ hp.ne_zero)
    (J := P ^ (n * P.ramificationIdx A - k) * Q)
    (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk, hQ])]
  constructor
  · intro H x hx
    obtain ⟨u, hu, w, hw, huw⟩ := Ideal.isCoprime_iff_exists.mp hc'
    have h1 : Ideal.Quotient.mk (P ^ (n * P.ramificationIdx A)) x =
        Ideal.Quotient.mk _ (x * w) := by
      rw [Ideal.Quotient.eq]
      have : x - x * w = x * u := by linear_combination (-x) * huw
      rw [this]
      exact Ideal.mul_mem_left _ _ hu
    rw [h1, ← mk_trace_eq_trace_quotient hp n hc' hQ (Ideal.mul_mem_left _ _ hw),
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact H _ (Ideal.mul_mem_mul hx hw)
  · intro H x hx
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
      mk_trace_eq_trace_quotient hp n hc' hQ (Ideal.mul_le_right hx)]
    exact H x (Ideal.mul_le_left hx)
end KStar.Ram
