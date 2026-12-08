-- Prove2me | solution 1 for GlobalTheory.FrameLog.graph_inv
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:44:05.78392+00:00
-- url     : https://prove2.me/submissions/e7103b46-2fd0-49f1-8f5b-55dba9403344

import Mathlib.Algebra.Ring.Basic

set_option autoImplicit false

variable {A : Type} [Ring A] {e y m b m' : A}

theorem solution (he : e * e = e) (h1 : (e * y * e + (1 - e)) * m = 1)
    (h2 : m * (e * y * e + (1 - e)) = 1)
    (h1' : (e * (y * b) * e + (1 - e)) * m' = 1)
    (h2' : m' * (e * (y * b) * e + (1 - e)) = 1)
    (hb : (1 - e) * b * e = 0) :
    (1 - e) * (y * b) * m' * e = (1 - e) * y * m * e := by
  have hqe : (1 - e) * e = 0 := by
    rw [sub_mul, one_mul, he, sub_self]
  have hqq : (1 - e) * (1 - e) = 1 - e := by
    rw [mul_sub, mul_one, hqe, sub_zero]
  have hqa : (1 - e) * (e * (y * b) * e + (1 - e)) = 1 - e := by
    rw [mul_add]
    simp only [← mul_assoc, hqe, zero_mul, zero_add, hqq]
  have hqm' : (1 - e) * m' = 1 - e := by
    calc
      (1 - e) * m' = ((1 - e) * (e * (y * b) * e + (1 - e))) * m' := by rw [hqa]
      _ = (1 - e) * ((e * (y * b) * e + (1 - e)) * m') := mul_assoc _ _ _
      _ = 1 - e := by rw [h1', mul_one]
  have hm'e : m' * e = e * (m' * e) := by
    have h := congrArg (fun x : A => x * e) hqm'
    rw [mul_assoc, hqe, sub_mul, one_mul] at h
    exact sub_eq_zero.mp h
  have hbe : b * e = e * b * e := by
    have h := hb
    rw [sub_mul, one_mul, sub_mul] at h
    exact sub_eq_zero.mp h
  have hqbm : (1 - e) * (b * (m' * e)) = 0 := by
    calc
      (1 - e) * (b * (m' * e)) = ((1 - e) * b * e) * (m' * e) := by
        simpa only [mul_assoc] using congrArg (fun t : A => (1 - e) * (b * t)) hm'e
      _ = 0 := by rw [hb, zero_mul]
  have ham : (e * y * e + (1 - e)) * (b * (m' * e)) = e := by
    calc
      (e * y * e + (1 - e)) * (b * (m' * e)) =
          (e * (y * b) * e + (1 - e)) * (m' * e) := by
        rw [add_mul, add_mul, hqbm]
        have hqm'e : (1 - e) * (m' * e) = 0 := by rw [← mul_assoc, hqm', hqe]
        rw [hqm'e, add_zero, add_zero]
        calc
          e * y * e * (b * (m' * e)) = e * y * (e * b * e) * (m' * e) := by
            simpa only [mul_assoc] using congrArg (fun t : A => e * y * e * (b * t)) hm'e
          _ = e * y * (b * e) * (m' * e) := by rw [hbe]
          _ = e * (y * b) * e * (m' * e) := by simp only [mul_assoc]
      _ = e := by rw [← mul_assoc, h1', one_mul]
  have hbme : b * (m' * e) = m * e := by
    calc
      b * (m' * e) = (m * (e * y * e + (1 - e))) * (b * (m' * e)) := by rw [h2, one_mul]
      _ = m * ((e * y * e + (1 - e)) * (b * (m' * e))) := mul_assoc _ _ _
      _ = m * e := by rw [ham]
  calc
    (1 - e) * (y * b) * m' * e = (1 - e) * y * (b * (m' * e)) := by simp only [mul_assoc]
    _ = (1 - e) * y * (m * e) := by rw [hbme]
    _ = (1 - e) * y * m * e := by simp only [mul_assoc]

#print axioms solution
