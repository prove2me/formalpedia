-- Prove2me | solution 1 for MMSAuditStability.evalHom_homLinPow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:28:49.092715+00:00
-- url     : https://prove2.me/submissions/293ba2c4-3373-4c6e-89f4-048a3bae2b6c

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_40.hex_bb.Thm_MMSAuditStability_evalHom_homMulLin

open MMSAuditStability

theorem solution (x y A B : Int) (d : Nat) :
    evalHom x y (homLinPow A B d) = (A * x + B * y) ^ d := by
  induction d with
  | zero =>
    simp only [homLinPow, evalHom, List.length_nil, Int.pow_zero]
    rw [Int.mul_one, Int.mul_zero, Int.add_zero]
  | succ m ih =>
    change evalHom x y (homMulLin A B (homLinPow A B m)) = (A * x + B * y) ^ (m + 1)
    rw [evalHom_homMulLin, ih, Int.pow_succ, Int.mul_comm]
