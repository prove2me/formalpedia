-- Prove2me | solution 1 for MMSAuditStability.length_toHomSubst
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:29:06.185697+00:00
-- url     : https://prove2.me/submissions/b57a0868-0a24-4db4-9d97-379831cc7ed7

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_cd.hex_7a.Thm_MMSAuditStability_length_homLinPow
import Theorems.hex_bd.hex_75.Thm_MMSAuditStability_length_homMulLin
import Theorems.hex_29.hex_ac.Thm_MMSAuditStability_length_polyAdd_eq
import Theorems.hex_27.hex_c2.Thm_MMSAuditStability_length_polyScale

open MMSAuditStability

theorem solution (A1 B1 A2 B2 : Int) (d : Nat) (p : List Int) :
    (toHomSubst A1 B1 A2 B2 d p).length = d + 1 := by
  induction d generalizing p with
  | zero =>
    cases p with
    | nil => rfl
    | cons _ _ => rfl
  | succ m ih =>
    cases p with
    | nil => simp [toHomSubst]
    | cons c cs =>
      unfold toHomSubst
      have h1 : (polyScale c (homLinPow A2 B2 (m + 1))).length = m + 2 := by
        rw [length_polyScale, length_homLinPow]
      have h2 : (homMulLin A1 B1 (toHomSubst A1 B1 A2 B2 m cs)).length = m + 2 := by
        rw [length_homMulLin, ih cs]
      rw [length_polyAdd_eq _ _ (by rw [h1, h2]), h1]
