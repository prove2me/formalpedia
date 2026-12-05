-- Prove2me | solution 1 for BsdTrackBSUTwoVarDivThm
-- status  : ACCEPTED   (prove)
-- author  : @miao
-- created : 2026-12-05T10:12:59.967162+00:00
-- url     : https://prove2.me/submissions/0617e404-28a6-4e85-bbb8-37cec6dbf363

import Mathlib

theorem solution {Λ : Type*} [CommRing Λ]
    (characteristic_ideal p_adic_l_ideal : Ideal Λ) (divisibility_holds : Prop)
    (hdiv : divisibility_holds) (hle : p_adic_l_ideal ≤ characteristic_ideal) :
    divisibility_holds ∧ p_adic_l_ideal ≤ characteristic_ideal := by
  exact ⟨hdiv, hle⟩

#print axioms solution
