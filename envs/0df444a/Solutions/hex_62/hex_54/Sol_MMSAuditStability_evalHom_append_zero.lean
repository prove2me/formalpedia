-- Prove2me | solution 1 for MMSAuditStability.evalHom_append_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:27:26.462227+00:00
-- url     : https://prove2.me/submissions/f9e120dc-10d5-4b5d-80fb-e8055f1386a0

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem solution (x y : Int) (p : List Int) :
    evalHom x y (p ++ [0]) = y * evalHom x y p := by
  induction p with
  | nil =>
    change 0 * (y ^ 0) + x * 0 = y * 0
    rw [Int.zero_mul, Int.mul_zero, Int.mul_zero]; rfl
  | cons a as ih =>
    change a * (y ^ (as ++ [0]).length) + x * evalHom x y (as ++ [0])
           = y * (a * (y ^ as.length) + x * evalHom x y as)
    have hlen : (as ++ [0]).length = as.length + 1 := by simp
    rw [hlen, Int.pow_succ, ih, Int.mul_add, Int.mul_left_comm y a (y ^ as.length),
        Int.mul_comm (y ^ as.length) y, Int.mul_left_comm x y (evalHom x y as)]
