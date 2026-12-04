-- Prove2me | solution 1 for LefebvreLemmas.alg_commuting_idempotents_diff_cube
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:40:28.544087+00:00
-- url     : https://prove2.me/submissions/2b3ea059-ce21-43aa-ae3d-205078c4a569

import Mathlib

set_option autoImplicit false

theorem solution {R : Type*} [Ring R] (e f : R) (he : e * e = e) (hf : f * f = f) (hc : e * f = f * e) :
    (e - f) * (e - f) * (e - f) = e - f := by
  have efe : e * f * e = e * f := by rw [mul_assoc, ← hc, ← mul_assoc, he]
  calc (e - f) * (e - f) * (e - f) = (e * e - e * f - f * e + f * f) * (e - f) := by noncomm_ring
    _ = (e + f - (e * f + e * f)) * (e - f) := by
      rw [show e * e - e * f - f * e + f * f = e + f - (e * f + e * f) by
        rw [he, hf, ← hc]; abel]
    _ = e * e - e * f + f * e - f * f - (e * f * e + e * f * e) + (e * (f * f) + e * (f * f)) := by
      noncomm_ring
    _ = e - f := by rw [he, hf, efe, ← hc]; abel
