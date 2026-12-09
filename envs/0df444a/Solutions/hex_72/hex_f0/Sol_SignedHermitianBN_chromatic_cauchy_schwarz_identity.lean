-- Prove2me | solution 1 for SignedHermitianBN.chromatic_cauchy_schwarz_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:35:24.513241+00:00
-- url     : https://prove2.me/submissions/cef3a97a-f64a-4dc1-822d-abf3b2d09f48

import Definitions.hex_f0.hex_85.Def_SignedHermitianBollobasNikiforovCore_81JB98

open SignedHermitianBN SignedHermitianBN.Z5

theorem solution (r S : Int) (xs : List Int) :
    sumSqDev r S xs = r * r * sumSqInt xs - 2 * r * S * sumInt xs + (xs.length : Int) * (S * S) := by
  induction xs with
  | nil =>
    dsimp [sumSqDev, sumSqInt, sumInt]
    omega
  | cons x rest ih =>
    dsimp [sumSqDev, sumSqInt, sumInt]
    have hpt : (r * x - S) * (r * x - S) = r * r * (x * x) - 2 * r * S * x + S * S := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm S (r * x)]
      have a1 : r * x * (r * x) = r * r * (x * x) := by
        rw [Int.mul_assoc r x (r * x), Int.mul_left_comm x r x, ← Int.mul_assoc r r (x * x)]
      have a2 : r * x * S = r * S * x := Int.mul_right_comm r x S
      have a3 : 2 * r * S * x = r * S * x + r * S * x := by
        have d2 : (2 : Int) = 1 + 1 := rfl
        rw [d2, Int.add_mul, Int.add_mul, Int.add_mul, Int.one_mul]
      rw [a1, a2, a3]; omega
    rw [ih, hpt, Int.mul_add (r * r), Int.mul_add (2 * r * S), Int.add_mul, Int.one_mul]
    omega
