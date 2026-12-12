-- Prove2me | solution 1 for CovariantQECGeometry.bhattacharyya_binary_tight_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:53:34.162928+00:00
-- url     : https://prove2.me/submissions/d1117ccb-f0e3-4082-9528-00ec77674be0

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5
import Theorems.hex_bc.hex_c5.Thm_CovariantQECGeometry_bhattacharyya_binary_exact_identity

open CovariantQECGeometry

theorem solution (u v d : Int) :
    (d * d - (v - u) * (v - u) - ((d - u) * (d - v) + u * v)) ^ 2
      = 4 * ((d - u) * (d - v)) * (u * v)
    ↔ (u = v ∨ u + v = d) := by
  have h := bhattacharyya_binary_exact_identity u v d
  constructor
  · intro heq
    have hsq : ((u - v) * (u + v - d)) * ((u - v) * (u + v - d)) = 0 := by grind
    have hmul : (u - v) * (u + v - d) = 0 := Int.mul_eq_zero.mp hsq |>.elim id id
    cases Int.mul_eq_zero.mp hmul with
    | inl h0 => left; omega
    | inr h0 => right; omega
  · intro hor
    cases hor with
    | inl huv => subst huv; grind
    | inr hsum =>
      have h0 : u + v - d = 0 := by omega
      rw [h0] at h
      grind
