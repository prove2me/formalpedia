-- Prove2me | solution 2 for AirrF39SrgSedentariness.sq_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:30:41.124426+00:00
-- url     : https://prove2.me/submissions/b738e90b-4d93-4797-a8ff-9b9fb027d5e9

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem solution (x y : Nat) :
    (x + y) * (x + y) = x * x + 2 * x * y + y * y := by
  have h1 : (x + y) * (x + y) = x * x + x * y + (y * x + y * y) := by
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  have h2 : y * x = x * y := Nat.mul_comm y x
  have h3 : 2 * x * y = x * y + x * y := by
    rw [Nat.two_mul, Nat.add_mul]
  omega
