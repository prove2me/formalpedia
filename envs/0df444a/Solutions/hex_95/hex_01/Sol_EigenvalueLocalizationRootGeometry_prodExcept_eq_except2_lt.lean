-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.prodExcept_eq_except2_lt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:06:49.478608+00:00
-- url     : https://prove2.me/submissions/7974210a-9452-4570-bfe5-6f087446bba6

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry
theorem solution (x : Nat → Int) (i j : Nat) :
    ∀ m : Nat, m < j → prodExcept x i m = prodExcept2 x i j m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    have h1 : m + 1 ≠ j := by omega
    simp [prodExcept, prodExcept2, ih (by omega), h1]
