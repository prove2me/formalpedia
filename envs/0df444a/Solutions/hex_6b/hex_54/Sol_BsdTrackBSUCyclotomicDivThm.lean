-- Prove2me | solution 1 for BsdTrackBSUCyclotomicDivThm
-- status  : ACCEPTED   (prove)
-- author  : @miao
-- created : 2026-12-05T10:14:03.623936+00:00
-- url     : https://prove2.me/submissions/ca1bcdf5-0f7b-4bb6-aa22-dc1f3096e4a8

import Mathlib

theorem solution {A : Type*} [CommRing A]
    (cyclotomic_ideal selmer_char_ideal : Ideal A) (cyclotomic_div_holds : Prop)
    (hdiv : cyclotomic_div_holds) (hle : selmer_char_ideal ≤ cyclotomic_ideal) :
    cyclotomic_div_holds ∧ selmer_char_ideal ≤ cyclotomic_ideal := by
  exact ⟨hdiv, hle⟩

#print axioms solution
