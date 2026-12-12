-- Prove2me | solution 1 for PermutohedronHallSharp.omegaA_mono
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:29:43.503926+00:00
-- url     : https://prove2.me/submissions/6d1365be-803a-41cd-b705-dabff2ff9ac8

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF
import Theorems.hex_98.hex_ee.Thm_PermutohedronHallSharp_omegaA_mono_step

open PermutohedronHallSharp

theorem solution (a b : Nat) (ha : a ≥ 1) (hab : a ≤ b) :
    omegaA a ≤ omegaA b := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases h : a ≤ k
    · exact Int.le_trans (ih h) (omegaA_mono_step k (by omega))
    · have heq : a = k + 1 := by omega
      rw [heq]
      exact Int.le_refl _
