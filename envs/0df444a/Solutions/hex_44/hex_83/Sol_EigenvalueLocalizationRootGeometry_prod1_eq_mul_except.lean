-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.prod1_eq_mul_except
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:07:01.217949+00:00
-- url     : https://prove2.me/submissions/75dd5be8-d8e0-4c4f-ad67-7dce20b408c9

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry
theorem solution (x : Nat → Int) (i : Nat) :
    ∀ m : Nat, 1 ≤ i → i ≤ m → prod1 x m = x i * prodExcept x i m := by
  have lt : ∀ m : Nat, m < i → prod1 x m = prodExcept x i m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro h
      have h1 : m + 1 ≠ i := by omega
      simp [prod1, prodExcept, ih (by omega), h1]
  intro m
  induction m with
  | zero => intro h1 h2; omega
  | succ m ih =>
    intro h1 h2
    by_cases h : i = m + 1
    · subst h
      have e := lt m (Nat.lt_succ_self m)
      show prod1 x m * x (m+1) = x (m+1) * (prodExcept x (m+1) m * (if m + 1 = m + 1 then 1 else x (m+1)))
      rw [e]; simp [Int.mul_comm]
    · have h3 : ¬ (m + 1 = i) := fun e => h e.symm
      have e := ih h1 (by omega)
      show prod1 x m * x (m+1) = x i * (prodExcept x i m * (if m + 1 = i then 1 else x (m+1)))
      rw [if_neg h3, e, Int.mul_assoc]
