-- Prove2me | solution 1 for LinearSetReconciliation327.Main.vecOf_symmDiff_add
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:36:00.479137+00:00
-- url     : https://prove2.me/submissions/266c27d2-cb9d-49a2-a083-44067d1256de

import Mathlib
import Definitions.hex_d1.hex_f8.Def_LinearSetReconciliation327_Main_ZR_Base

open Finset

theorem solution (N : ℕ) (A B : Finset ℕ) :
    LinearSetReconciliation327.Main.Z.vecOf N (symmDiff A B) =
      LinearSetReconciliation327.Main.Z.vecOf N A + LinearSetReconciliation327.Main.Z.vecOf N B := by
  funext i
  simp only [LinearSetReconciliation327.Main.Z.vecOf, Pi.add_apply, mem_symmDiff]
  by_cases ha : i.val ∈ A <;> by_cases hb : i.val ∈ B <;> simp [ha, hb] <;> decide
