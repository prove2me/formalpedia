-- Prove2me | solution 1 for BsdTrackCGU31FamilyThm
-- status  : ACCEPTED   (prove)
-- author  : @miao
-- created : 2026-12-05T10:06:51.971986+00:00
-- url     : https://prove2.me/submissions/e5c84490-6f3c-408e-828f-391abc95afac

import Mathlib

theorem solution (prime_modulus : ℕ) (non_ordinary_active : Prop)
    (hact : non_ordinary_active) (hmod : 0 < prime_modulus) :
    non_ordinary_active ∧ 0 < prime_modulus := by
  exact ⟨hact, hmod⟩

#print axioms solution
