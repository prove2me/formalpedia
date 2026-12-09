-- Prove2me | solution 1 for SignedHermitianBN.newton_quintic_product_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:34:49.803316+00:00
-- url     : https://prove2.me/submissions/9ba762e0-b26b-41b0-ac4d-7dc0e8d8c80c

import Definitions.hex_f0.hex_85.Def_SignedHermitianBollobasNikiforovCore_81JB98

open SignedHermitianBN SignedHermitianBN.Z5

theorem solution (s p : Int) :
    s * (s * s - 3 * p) - s * (10 - (s * s - 2 * p)) + (s * s - p - 5) * s =
      3 * s * (s * s - 2 * p - 5) := by
  have e1 : (s * s - p - 5) * s = s * (s * s - p - 5) := Int.mul_comm _ s
  rw [e1, ← Int.mul_sub, ← Int.mul_add, Int.mul_assoc 3 s _]
  rw [Int.mul_left_comm 3 s _]
  congr 1
  omega
