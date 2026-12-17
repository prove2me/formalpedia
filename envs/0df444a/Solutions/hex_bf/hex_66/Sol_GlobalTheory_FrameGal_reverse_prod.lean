-- Prove2me | solution 1 for GlobalTheory.FrameGal.reverse_prod
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:33:10.705216+00:00
-- url     : https://prove2.me/submissions/6b4a00c8-e111-4a07-943c-dc776c543cf6

import Mathlib
set_option maxHeartbeats 400000

noncomputable section
open Polynomial
variable {K : Type} [Field K]

theorem solution (M : Multiset K) : (M.map fun m => X - C m).prod.reverse = (M.map fun m => 1 - C m * X).prod := by
  induction M using Multiset.induction_on with
  | empty => simpa using reverse_C (1 : K)
  | cons a M ih =>
    have h1 : (1 : K[X]).reverse = 1 := by simpa using reverse_C (1 : K)
    have hX : (X : K[X]).reverse = 1 := by simpa [h1] using reverse_X_mul (1 : K[X])
    have h2 : (X - C a : K[X]).reverse = 1 - C a * X := by
      have h : (X - C a : K[X]) = X + C (-a) := by simp [sub_eq_add_neg]
      rw [h, reverse_add_C]
      simp [hX]; ring
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Polynomial.reverse_mul_of_domain, ih, h2]

