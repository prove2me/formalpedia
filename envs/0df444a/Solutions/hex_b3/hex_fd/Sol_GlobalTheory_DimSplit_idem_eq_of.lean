-- Prove2me | solution 1 for GlobalTheory.DimSplit.idem_eq_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T08:09:12.867042+00:00
-- url     : https://prove2.me/submissions/201b5d5f-bad0-4ed1-be74-9373ba97dedd

import Mathlib

theorem aux {S : Type} [CommRing S] {a b : S} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (hab : ∀ q : PrimeSpectrum S, a ∉ q.asIdeal ↔ b ∉ q.asIdeal) : a * (1 - b) = 0 := by
  have hid : IsIdempotentElem (a * (1 - b)) := by
    unfold IsIdempotentElem at *
    have e : (a * (1 - b)) * (a * (1 - b)) = (a * a) * ((1 - b) * (1 - b)) := by ring
    have e2 : (1 - b) * (1 - b) = 1 - 2 * b + b * b := by ring
    rw [e, e2, ha, hb]; ring
  have hnil : IsNilpotent (a * (1 - b)) := by
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro I hI
    have hp : I.IsPrime := hI
    by_cases h : a ∈ I
    · exact I.mul_mem_right _ h
    · have hb' : b ∉ I := (hab ⟨I, hp⟩).1 h
      have : b * (1 - b) = 0 := by
        have := hb; unfold IsIdempotentElem at this; rw [mul_sub, mul_one, this, sub_self]
      have h2 : b * (1 - b) ∈ I := by rw [this]; exact I.zero_mem
      have h3 : 1 - b ∈ I := (hp.mem_or_mem h2).resolve_left hb'
      exact I.mul_mem_left _ h3
  exact hid.eq_zero_of_isNilpotent hnil

theorem solution {S : Type} [CommRing S] {a b : S} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (hab : ∀ q : PrimeSpectrum S, a ∉ q.asIdeal ↔ b ∉ q.asIdeal) : a = b := by
  have h1 := aux ha hb hab
  have h2 := aux hb ha (fun q => (hab q).symm)
  have e1 : a = a * b := by rw [mul_sub, mul_one] at h1; exact sub_eq_zero.mp h1
  have e2 : b = b * a := by rw [mul_sub, mul_one] at h2; exact sub_eq_zero.mp h2
  exact e1.trans ((mul_comm a b).trans e2.symm)
