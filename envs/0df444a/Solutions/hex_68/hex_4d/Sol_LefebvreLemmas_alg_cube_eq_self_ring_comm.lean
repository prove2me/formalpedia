-- Prove2me | solution 1 for LefebvreLemmas.alg_cube_eq_self_ring_comm
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:40:37.982617+00:00
-- url     : https://prove2.me/submissions/d5ab15c9-4083-4ac5-ad85-28abfd64e3a3

import Mathlib

set_option autoImplicit false

theorem solution {R : Type*} [Ring R] (h : ∀ x : R, x ^ 3 = x) (a b : R) : a * b = b * a := by
  have h3 : ∀ x : R, x * x * x = x := fun x => by rw [← pow_three']; exact h x
  have red : ∀ x : R, x * x = 0 → x = 0 := fun x hx => by
    rw [← h3 x, hx, zero_mul]
  have idem : ∀ e y : R, e * e = e → e * y = y * e := by
    intro e y he
    have k1 : e * y - e * y * e = 0 := red _ (by
      calc (e * y - e * y * e) * (e * y - e * y * e)
          = e * y * e * y - e * y * e * y * e - e * y * (e * e) * y
              + e * y * (e * e) * y * e := by noncomm_ring
        _ = 0 := by rw [he]; noncomm_ring)
    have k2 : y * e - e * y * e = 0 := red _ (by
      calc (y * e - e * y * e) * (y * e - e * y * e)
          = y * e * y * e - y * (e * e) * y * e - e * y * e * y * e
              + e * y * (e * e) * y * e := by noncomm_ring
        _ = 0 := by rw [he]; noncomm_ring)
    rw [sub_eq_zero.mp k1, sub_eq_zero.mp k2]
  let Z : R → Prop := fun c => ∀ y, c * y = y * c
  have sqc : ∀ x, Z (x * x) := fun x y => idem (x * x) y (by
    calc x * x * (x * x) = x * x * x * x := by noncomm_ring
      _ = x * x := by rw [h3])
  have Zadd : ∀ c d, Z c → Z d → Z (c + d) := fun c d hc hd y => by
    rw [add_mul, mul_add, hc y, hd y]
  have Zsub : ∀ c d, Z c → Z d → Z (c - d) := fun c d hc hd y => by
    rw [sub_mul, mul_sub, hc y, hd y]
  have Zneg : ∀ c, Z c → Z (-c) := fun c hc y => by rw [neg_mul, mul_neg, hc y]
  have Z1 : Z 1 := fun y => by rw [one_mul, mul_one]
  have hrel : a * a + a * a + a * a + (a + a + a) = 0 := by
    have e : (a + 1) * (a + 1) * (a + 1)
        = a * a * a + (a * a + a * a + a * a) + (a + a + a) + 1 := by noncomm_ring
    have h' := h3 (a + 1)
    rw [e, h3] at h'
    calc a * a + a * a + a * a + (a + a + a)
        = (a + (a * a + a * a + a * a) + (a + a + a) + 1) - (a + 1) := by abel
      _ = 0 := by rw [h', sub_self]
  have key : a = -(a * a + a * a + a * a) - ((a + 1) * (a + 1) - a * a - 1) := by
    have e2 : (a + 1) * (a + 1) = a * a + a + a + 1 := by noncomm_ring
    rw [e2, eq_neg_of_add_eq_zero_left hrel]
    abel
  have hZ : Z (-(a * a + a * a + a * a) - ((a + 1) * (a + 1) - a * a - 1)) :=
    Zsub _ _ (Zneg _ (Zadd _ _ (Zadd _ _ (sqc a) (sqc a)) (sqc a)))
      (Zsub _ _ (Zsub _ _ (sqc (a + 1)) (sqc a)) Z1)
  rw [← key] at hZ
  exact hZ b
