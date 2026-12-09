-- Prove2me | solution 1 for LaplacianSnnQuantum.thm5_signed_join_quotient_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:31:16.260896+00:00
-- url     : https://prove2.me/submissions/e889271d-01ae-48e9-8f68-9c139d6143ed

import Definitions.hex_e7.hex_13.Def_LaplacianSnnQuantumCore_84C8Y9

open LaplacianSnnQuantum LaplacianSnnQuantum.ZEis

theorem solution (b r lam : Int) :
    let a := (b - 1) * (r - 1)
    lam * lam - (a + b + r) * lam + b * r = (lam - 1) * (lam - b * r) := by
  dsimp only
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.one_mul, Int.mul_one]
  have c1 : (b * r) * lam = lam * (b * r) := Int.mul_comm (b * r) lam
  omega
