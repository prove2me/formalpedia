-- Prove2me | solution 1 for Immanant3CycleRG.algebraic_product_telescoping_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:01:27.132293+00:00
-- url     : https://prove2.me/submissions/cdbfe4da-119a-49df-8ea5-157f1b66af75

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution (eta sigma : Int) (heta : 0 ≤ eta) (hsig : 0 ≤ sigma) :
    (1 + eta) * (1 - sigma - eta) ≤ 1 - sigma := by
  have h1 : (1 + eta) * (1 - sigma - eta) = 1 - sigma - eta * sigma - eta * eta := by
    rw [Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_sub, Int.mul_one]
    omega
  have h2 : 0 ≤ eta * sigma := Int.mul_nonneg heta hsig
  have h3 : 0 ≤ eta * eta := Int.mul_nonneg heta heta
  omega
