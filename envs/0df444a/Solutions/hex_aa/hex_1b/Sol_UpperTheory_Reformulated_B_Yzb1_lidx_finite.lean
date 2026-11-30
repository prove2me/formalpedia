-- Prove2me | solution 1 for UpperTheory.Reformulated.B.Yzb1.lidx_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:56:51.864814+00:00
-- url     : https://prove2.me/submissions/76dff68f-93b5-45fc-a497-43c9fd245b83

import Mathlib
import Definitions.hex_ec.hex_37.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocLenEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
private lemma UpperTheory.Reformulated.B.Yzb1.locLen_eq_zero {R V : Type*} [CommRing R] [AddCommGroup V]
    [_root_.Module R V] (p : Ideal R) [p.IsPrime] (A C : Submodule R V)
    (h : UpperTheory.Reformulated.B.Yzb1.localization₂ p A ≤ UpperTheory.Reformulated.B.Yzb1.localization₂ p C) :
    UpperTheory.Reformulated.B.Yzb1.locLen p A C = 0 := by
  have hs : Subsingleton (↥(UpperTheory.Reformulated.B.Yzb1.localization₂ p A) ⧸
      Submodule.comap (UpperTheory.Reformulated.B.Yzb1.localization₂ p A).subtype (UpperTheory.Reformulated.B.Yzb1.localization₂ p C)) := by
    rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
    exact h
  have hl := (Module.length_eq_zero_iff (R := R)).mpr hs
  show (Module.length R _).toNat = 0
  rw [hl]
  rfl
private lemma UpperTheory.Reformulated.B.Yzb1.localization_le_localization_inf {R V : Type*} [CommRing R] [AddCommGroup V]
    [_root_.Module R V] (p : Ideal R) [p.IsPrime] (A B : Submodule R V) (s : R) (hs : s ∉ p)
    (h : ∀ x ∈ A, s • x ∈ B) :
    UpperTheory.Reformulated.B.Yzb1.localization₂ p A ≤ UpperTheory.Reformulated.B.Yzb1.localization₂ p (A ⊓ B) := by
  rintro x ⟨t, ht, hx⟩
  refine ⟨s * t, p.primeCompl.mul_mem hs ht, ?_⟩
  rw [mul_smul]
  exact ⟨A.smul_mem s hx, h _ hx⟩
end

set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Yzb1
theorem _root_.solution :
    ∀ {K V : Type} [inst : Field K] [NumberField K] [inst_2 : AddCommGroup V]
      [inst_3 : _root_.Module (NumberField.RingOfIntegers K) V] (A B : Submodule (NumberField.RingOfIntegers K) V)
      (s : NumberField.RingOfIntegers K),
      s ≠ (0 : NumberField.RingOfIntegers K) →
        (∀ x ∈ A, s • x ∈ B) →
          (∀ x ∈ B, s • x ∈ A) →
            {w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) |
                UpperTheory.Reformulated.B.Yzb1.lidx w.asIdeal A B ≠ (0 : ℤ)}.Finite := by
  intro K V _ _ _ _ A B s hs hAB hBA
  have hI : Ideal.span {s} ≠ (0 : Ideal (NumberField.RingOfIntegers K)) := by
    simpa using hs
  refine (Ideal.finite_factors hI).subset ?_
  intro w hw
  by_contra hc
  have hsw : s ∉ w.asIdeal := fun hm => hc (Ideal.dvd_span_singleton.mpr hm)
  apply hw
  have h1 := UpperTheory.Reformulated.B.Yzb1.locLen_eq_zero w.asIdeal A (A ⊓ B)
    (UpperTheory.Reformulated.B.Yzb1.localization_le_localization_inf w.asIdeal A B s hsw hAB)
  have h2 := UpperTheory.Reformulated.B.Yzb1.locLen_eq_zero w.asIdeal B (A ⊓ B)
    (by rw [inf_comm]; exact UpperTheory.Reformulated.B.Yzb1.localization_le_localization_inf w.asIdeal B A s hsw hBA)
  show ((UpperTheory.Reformulated.B.Yzb1.locLen w.asIdeal A (A ⊓ B) : ℕ) : ℤ) -
    ((UpperTheory.Reformulated.B.Yzb1.locLen w.asIdeal B (A ⊓ B) : ℕ) : ℤ) = 0
  rw [h1, h2]
  simp
end UpperTheory.Reformulated.B.Yzb1
