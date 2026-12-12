-- Prove2me | solution 1 for MMSAuditStability.evalColsSum_eq_evalBHomRect
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:34:41.244577+00:00
-- url     : https://prove2.me/submissions/5f41ef71-5265-4911-83ae-c7069a7e0dac

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_33.hex_a5.Thm_MMSAuditStability_evalColsSum_cons
import Theorems.hex_a0.hex_79.Thm_MMSAuditStability_evalColsSum_nil
import Theorems.hex_4a.hex_a2.Thm_MMSAuditStability_evalColsSum_zero
import Theorems.hex_62.hex_60.Thm_MMSAuditStability_evalHom_toHomSubst
import Theorems.hex_82.hex_3f.Thm_MMSAuditStability_length_toHomSubst

open MMSAuditStability

theorem solution (U1 U2 U3 U4 x y aw bw : Int) (du dw : Nat) (P : BPoly) :
    evalColsSum x y aw bw dw (P.map (toHomSubst U1 U2 U3 U4 du)) 0 (du + 1)
    = evalBHom (U1 * x + U2 * y) (U3 * x + U4 * y) du aw bw dw P := by
  induction dw generalizing P with
  | zero =>
    cases P with
    | nil => exact evalColsSum_nil x y aw bw 0 0 (du + 1)
    | cons r rs =>
      change evalColsSum x y aw bw 0 (toHomSubst U1 U2 U3 U4 du r :: rs.map (toHomSubst U1 U2 U3 U4 du)) 0 (du + 1)
             = evalHomSubst (U1 * x + U2 * y) (U3 * x + U4 * y) du r
      rw [evalColsSum_zero x y aw bw _ _ 0 (du + 1) (by rw [length_toHomSubst]; omega)]
      simp only [List.drop_zero]
      rw [evalHom_toHomSubst]
  | succ m ih =>
    cases P with
    | nil => exact evalColsSum_nil x y aw bw (m + 1) 0 (du + 1)
    | cons r rs =>
      change evalColsSum x y aw bw (m + 1) (toHomSubst U1 U2 U3 U4 du r :: rs.map (toHomSubst U1 U2 U3 U4 du)) 0 (du + 1)
             = evalHomSubst (U1 * x + U2 * y) (U3 * x + U4 * y) du r * (bw ^ (m + 1))
               + aw * evalBHom (U1 * x + U2 * y) (U3 * x + U4 * y) du aw bw m rs
      rw [evalColsSum_cons x y aw bw m _ _ 0 (du + 1) (by rw [length_toHomSubst]; omega)]
      simp only [List.drop_zero]
      rw [evalHom_toHomSubst, ih rs]
