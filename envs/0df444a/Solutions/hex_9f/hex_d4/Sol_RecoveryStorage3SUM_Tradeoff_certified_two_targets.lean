-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.certified_two_targets
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:13:18.489915+00:00
-- url     : https://prove2.me/submissions/f72557e6-6570-44c8-9d95-ef19f92e8f95

import Mathlib

set_option autoImplicit false

theorem solution (P O : Finset (ℤ × ℤ)) (hO : O ⊆ P) (c c' : ℤ) (hc : c ≠ c')
    (h1 : ∑ x ∈ P, (x.1 + x.2 - c) ^ 2 = ∑ x ∈ O, (x.1 + x.2 - c) ^ 2)
    (h2 : ∑ x ∈ P, (x.1 + x.2 - c') ^ 2 = ∑ x ∈ O, (x.1 + x.2 - c') ^ 2) :
    P ⊆ O := by
  have key : ∀ d : ℤ, ∑ x ∈ P, (x.1 + x.2 - d) ^ 2 = ∑ x ∈ O, (x.1 + x.2 - d) ^ 2 →
      ∀ x ∈ P, x ∉ O → x.1 + x.2 = d := by
    intro d hd x hxP hxO
    have hsplit := Finset.sum_sdiff (f := fun x : ℤ × ℤ => (x.1 + x.2 - d) ^ 2) hO
    have hz : ∑ y ∈ P \ O, (y.1 + y.2 - d) ^ 2 = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (y.1 + y.2 - d))).mp hz
    have := hall x (Finset.mem_sdiff.mpr ⟨hxP, hxO⟩)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  intro x hx
  by_contra hxO
  have e1 := key c h1 x hx hxO
  have e2 := key c' h2 x hx hxO
  exact hc (e1.symm.trans e2)
