-- Prove2me | solution 1 for GlobalTheory.TrueChars.absNorm_span_of_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:29:01.097152+00:00
-- url     : https://prove2.me/submissions/09ec6b98-2b7b-48f6-ab9f-7757d1173ee9

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharactersPrescribedValues
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalAdditiveCharApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
open Formalism.L2.Host (HChar atFin IsUnitAt)
noncomputable section
open GlobalTheory GlobalTheory.TrueChars
namespace GlobalTheory.TrueChars
theorem _root_.solution {K : Type} [Field K] [NumberField K] (h2 : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    {a b : 𝓞 K} (hab : a * b = p) (ha : ¬ IsUnit a) (hb : ¬ IsUnit b) : Ideal.absNorm (Ideal.span {b}) = p := by
  have hprod : Ideal.absNorm (Ideal.span {b}) * Ideal.absNorm (Ideal.span {a}) = p ^ 2 := by
    rw [← map_mul, Ideal.span_singleton_mul_span_singleton, mul_comm, hab, Ideal.absNorm_span_natCast,
      RingOfIntegers.rank, h2]
  obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro _ hprod)
  interval_cases i
  · rw [pow_zero, Ideal.absNorm_eq_one_iff, Ideal.span_singleton_eq_top] at he
    exact absurd he hb
  · rw [he, pow_one]
  · rw [he] at hprod
    have h1 : Ideal.absNorm (Ideal.span {a}) = 1 :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by rw [hprod, mul_one])
    rw [Ideal.absNorm_eq_one_iff, Ideal.span_singleton_eq_top] at h1
    exact absurd h1 ha
end GlobalTheory.TrueChars
