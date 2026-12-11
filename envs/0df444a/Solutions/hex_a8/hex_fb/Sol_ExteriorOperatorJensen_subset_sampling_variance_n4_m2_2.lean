-- Prove2me | solution 2 for ExteriorOperatorJensen.subset_sampling_variance_n4_m2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:09:59.872896+00:00
-- url     : https://prove2.me/submissions/749ec4c9-37da-4bed-aad4-a9b5094001d6

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution (a1 a2 a3 a4 S : Int) (h : a1 + a2 + a3 + a4 = S) :
    4 * ((2 * (a1 + a2) - S) * (2 * (a1 + a2) - S)
       + (2 * (a1 + a3) - S) * (2 * (a1 + a3) - S)
       + (2 * (a1 + a4) - S) * (2 * (a1 + a4) - S)
       + (2 * (a2 + a3) - S) * (2 * (a2 + a3) - S)
       + (2 * (a2 + a4) - S) * (2 * (a2 + a4) - S)
       + (2 * (a3 + a4) - S) * (2 * (a3 + a4) - S))
    = 2 * ((4 * a1 - S) * (4 * a1 - S)
         + (4 * a2 - S) * (4 * a2 - S)
         + (4 * a3 - S) * (4 * a3 - S)
         + (4 * a4 - S) * (4 * a4 - S)) := by
  -- Use centered variables x_i = 4*a_i - S (with x1 + x2 + x3 + x4 = 0)!
  let x1 := 4 * a1 - S
  let x2 := 4 * a2 - S
  let x3 := 4 * a3 - S
  let x4 := 4 * a4 - S
  have hsum : x1 + x2 + x3 + x4 = 0 := by omega
  have r12 : 2 * (2 * (a1 + a2) - S) = x1 + x2 := by omega
  have r13 : 2 * (2 * (a1 + a3) - S) = x1 + x3 := by omega
  have r14 : 2 * (2 * (a1 + a4) - S) = x1 + x4 := by omega
  have r23 : 2 * (2 * (a2 + a3) - S) = x2 + x3 := by omega
  have r24 : 2 * (2 * (a2 + a4) - S) = x2 + x4 := by omega
  have r34 : 2 * (2 * (a3 + a4) - S) = x3 + x4 := by omega
  have sq4 : ∀ u : Int, 4 * (u * u) = (2 * u) * (2 * u) := by
    intro u
    rw [Int.mul_assoc 2 u (2 * u), ← Int.mul_assoc u 2 u, Int.mul_comm u 2,
        Int.mul_assoc 2 u u, ← Int.mul_assoc 2 2 (u * u)]
    omega
  have hL : 4 * ((2 * (a1 + a2) - S) * (2 * (a1 + a2) - S)
       + (2 * (a1 + a3) - S) * (2 * (a1 + a3) - S)
       + (2 * (a1 + a4) - S) * (2 * (a1 + a4) - S)
       + (2 * (a2 + a3) - S) * (2 * (a2 + a3) - S)
       + (2 * (a2 + a4) - S) * (2 * (a2 + a4) - S)
       + (2 * (a3 + a4) - S) * (2 * (a3 + a4) - S))
      = (x1 + x2) * (x1 + x2) + (x1 + x3) * (x1 + x3) + (x1 + x4) * (x1 + x4)
      + (x2 + x3) * (x2 + x3) + (x2 + x4) * (x2 + x4) + (x3 + x4) * (x3 + x4) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    rw [sq4, sq4, sq4, sq4, sq4, sq4, r12, r13, r14, r23, r24, r34]
  rw [hL]
  change (x1 + x2) * (x1 + x2) + (x1 + x3) * (x1 + x3) + (x1 + x4) * (x1 + x4)
      + (x2 + x3) * (x2 + x3) + (x2 + x4) * (x2 + x4) + (x3 + x4) * (x3 + x4)
      = 2 * (x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4)
  have e : ∀ u v : Int, (u + v) * (u + v) = u * u + v * v + 2 * (u * v) := by
    intro u v; rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]; omega
  rw [e x1 x2, e x1 x3, e x1 x4, e x2 x3, e x2 x4, e x3 x4]
  have h0 : (x1 + x2 + x3 + x4) * (x1 + x2 + x3 + x4) = 0 := by rw [hsum]; rfl
  have hexp : (x1 + x2 + x3 + x4) * (x1 + x2 + x3 + x4)
      = x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4
        + 2 * (x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 + x3 * x4) := by
    have p1 := e (x1 + x2) (x3 + x4)
    have p2 := e x1 x2
    have p3 := e x3 x4
    have p4 : (x1 + x2) * (x3 + x4) = x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have ha : x1 + x2 + x3 + x4 = (x1 + x2) + (x3 + x4) := by omega
    rw [ha, p1, p2, p3, p4]
    omega
  omega
