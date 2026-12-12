-- Prove2me | solution 1 for OV99.cmpMono_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:54:26.749221+00:00
-- url     : https://prove2.me/submissions/f906294b-b3aa-4efe-9b79-184b4157cc33

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem solution {m1 m2 : Mono} (h : cmpMono m1 m2 = .eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil =>
    cases m2 with
    | nil => rfl
    | cons _ _ => simp [cmpMono] at h
  | cons a as ih =>
    cases m2 with
    | nil => simp [cmpMono] at h
    | cons b bs =>
      simp only [cmpMono] at h
      cases hlt : Nat.blt a b
      · rw [hlt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases heq : Nat.beq a b
        · rw [heq] at h; simp at h
        · rw [heq] at h; simp only [↓reduceIte] at h
          have hab : a = b := Nat.eq_of_beq_eq_true heq
          rw [hab, ih h]
      · rw [hlt] at h; simp at h
