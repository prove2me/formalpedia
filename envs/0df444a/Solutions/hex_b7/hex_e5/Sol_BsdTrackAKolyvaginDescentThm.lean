-- Prove2me | solution 1 for BsdTrackAKolyvaginDescentThm
-- status  : ACCEPTED   (prove)
-- author  : @miao
-- created : 2026-12-05T10:09:54.38315+00:00
-- url     : https://prove2.me/submissions/ba917598-8f36-4e0e-b8b4-2f15dd5f89ff

import Mathlib

theorem solution
    (euler_system_compatible : Prop) (selmer_annihilator_order : ℕ)
    (hcompat : euler_system_compatible) (hord : 0 < selmer_annihilator_order) :
    euler_system_compatible ∧ 0 < selmer_annihilator_order := by
  exact ⟨hcompat, hord⟩

#print axioms solution
