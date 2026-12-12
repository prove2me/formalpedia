-- Prove2me | solution 1 for MMSAuditStability.evalHom_toHomSubst
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:29:39.720146+00:00
-- url     : https://prove2.me/submissions/b384437a-301e-4eff-8f25-3a1d45b2d372

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_a3.hex_ea.Thm_MMSAuditStability_evalHom_add_eq
import Theorems.hex_57.hex_01.Thm_MMSAuditStability_evalHom_homLinPow
import Theorems.hex_40.hex_bb.Thm_MMSAuditStability_evalHom_homMulLin
import Theorems.hex_dd.hex_3a.Thm_MMSAuditStability_evalHom_replicate_zero
import Theorems.hex_a9.hex_03.Thm_MMSAuditStability_evalHom_scale
import Theorems.hex_cd.hex_7a.Thm_MMSAuditStability_length_homLinPow
import Theorems.hex_bd.hex_75.Thm_MMSAuditStability_length_homMulLin
import Theorems.hex_27.hex_c2.Thm_MMSAuditStability_length_polyScale
import Theorems.hex_82.hex_3f.Thm_MMSAuditStability_length_toHomSubst

open MMSAuditStability

theorem solution (x y A1 B1 A2 B2 : Int) (d : Nat) (p : List Int) :
    evalHom x y (toHomSubst A1 B1 A2 B2 d p)
    = evalHomSubst (A1 * x + B1 * y) (A2 * x + B2 * y) d p := by
  induction d generalizing p with
  | zero =>
    cases p with
    | nil =>
      change evalHom x y [0] = 0
      change 0 * (y ^ 0) + x * 0 = 0
      rw [Int.zero_mul, Int.mul_zero]; rfl
    | cons c _ =>
      change c * (y ^ 0) + x * 0 = c
      rw [Int.pow_zero, Int.mul_one, Int.mul_zero, Int.add_zero]
  | succ m ih =>
    cases p with
    | nil => exact evalHom_replicate_zero x y (m + 2)
    | cons c cs =>
      unfold toHomSubst
      have h1 : (polyScale c (homLinPow A2 B2 (m + 1))).length = m + 2 := by
        rw [length_polyScale, length_homLinPow]
      have h2 : (homMulLin A1 B1 (toHomSubst A1 B1 A2 B2 m cs)).length = m + 2 := by
        rw [length_homMulLin, length_toHomSubst]
      rw [evalHom_add_eq x y _ _ (by rw [h1, h2]), evalHom_scale, evalHom_homLinPow,
          evalHom_homMulLin, ih cs]
      rfl
