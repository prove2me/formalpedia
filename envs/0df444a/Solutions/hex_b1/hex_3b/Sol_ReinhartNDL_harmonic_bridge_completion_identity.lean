-- Prove2me | solution 1 for ReinhartNDL.harmonic_bridge_completion_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:39:52.536396+00:00
-- url     : https://prove2.me/submissions/e2c8fafe-1fe3-49fe-bc40-173a7194244e

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK
import Theorems.hex_1a.hex_e6.Thm_ReinhartNDL_mul_interchange
import Theorems.hex_37.hex_e1.Thm_ReinhartNDL_mul_sq
import Theorems.hex_7f.hex_fa.Thm_ReinhartNDL_sq_add
import Theorems.hex_13.hex_e6.Thm_ReinhartNDL_sq_sub

open ReinhartNDL

theorem solution (a b u v t : Int) :
    (a + b) * (a * ((u + t) * (u + t)) + b * ((-v + t) * (-v + t)))
      - a * b * ((u + v) * (u + v))
      = ((a + b) * t + a * u - b * v) * ((a + b) * t + a * u - b * v) := by
  have hvt : (-v + t) * (-v + t) = v * v - 2 * (v * t) + t * t := by
    have heq : -v + t = t - v := by omega
    rw [heq, sq_sub t v, Int.mul_comm t v]
    omega
  rw [sq_add u t, hvt, sq_add u v]
  let S : Int := a + b
  let R : Int := a * u - b * v
  have hRHS : (S * t + R) * (S * t + R) = (S * S) * (t * t) + 2 * (S * (R * t)) + R * R := by
    rw [sq_add (S * t) R, mul_sq S t]
    have hmid : (S * t) * R = S * (R * t) := by
      rw [Int.mul_assoc S t R, Int.mul_comm t R]
    rw [hmid]
  have hR_eq : (a + b) * t + a * u - b * v = S * t + R := by
    dsimp only [S, R]
    omega
  rw [hR_eq, hRHS]
  have hT2 : S * (a * (t * t) + b * (t * t)) = (S * S) * (t * t) := by
    rw [← Int.add_mul a b (t * t), Int.mul_assoc S (a + b) (t * t)]
  have hT1 : S * (a * (2 * (u * t)) - b * (2 * (v * t))) = 2 * (S * (R * t)) := by
    have ha1 : a * (2 * (u * t)) = 2 * ((a * u) * t) := by
      rw [← Int.mul_assoc a 2 (u * t), Int.mul_comm a 2, Int.mul_assoc 2 a (u * t), ← Int.mul_assoc a u t]
    have hb1 : b * (2 * (v * t)) = 2 * ((b * v) * t) := by
      rw [← Int.mul_assoc b 2 (v * t), Int.mul_comm b 2, Int.mul_assoc 2 b (v * t), ← Int.mul_assoc b v t]
    rw [ha1, hb1, ← Int.mul_sub 2, ← Int.sub_mul (a * u) (b * v) t]
    rw [← Int.mul_assoc S 2 (R * t), Int.mul_comm S 2, Int.mul_assoc 2 S (R * t)]
  have hT0 : S * (a * (u * u) + b * (v * v)) - a * b * (u * u + 2 * (u * v) + v * v) = R * R := by
    dsimp only [S, R]
    rw [sq_sub (a * u) (b * v), mul_sq a u, mul_sq b v, mul_interchange a u b v]
    rw [Int.add_mul a b, Int.mul_add a, Int.mul_add b]
    rw [← Int.mul_assoc a a (u * u), ← Int.mul_assoc a b (v * v),
        ← Int.mul_assoc b a (u * u), ← Int.mul_assoc b b (v * v), Int.mul_comm b a]
    rw [Int.mul_add (a * b), Int.mul_add (a * b)]
    have h2 : a * b * (2 * (u * v)) = 2 * (a * b * (u * v)) := by
      rw [← Int.mul_assoc (a * b) 2 (u * v), Int.mul_comm (a * b) 2, Int.mul_assoc 2 (a * b) (u * v)]
    rw [h2]
    omega
  have hSplit :
      a * (u * u + 2 * (u * t) + t * t) + b * (v * v - 2 * (v * t) + t * t)
        = (a * (u * u) + b * (v * v)) + (a * (2 * (u * t)) - b * (2 * (v * t)))
          + (a * (t * t) + b * (t * t)) := by
    rw [Int.mul_add a, Int.mul_add a, Int.mul_add b, Int.mul_sub b]
    omega
  change S * (a * (u * u + 2 * (u * t) + t * t) + b * (v * v - 2 * (v * t) + t * t))
      - a * b * (u * u + 2 * (u * v) + v * v)
      = S * S * (t * t) + 2 * (S * (R * t)) + R * R
  rw [hSplit, Int.mul_add S, Int.mul_add S]
  omega
