-- Prove2me | solution 1 for SquareMaximality.Windows.mem_internalRunStarts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:08:57.32092+00:00
-- url     : https://prove2.me/submissions/1ef246d7-8318-4905-a0a1-0856fa393d79

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Theorems.hex_23.hex_b9.Thm_SquareMaximality_Windows_mem_line
import Theorems.hex_a3.hex_bf.Thm_SquareMaximality_Windows_mem_window
import Theorems.hex_80.hex_b6.Thm_SquareMaximality_Windows_mem_validWindowStarts
import Theorems.hex_7a.hex_82.Thm_SquareMaximality_Windows_mem_meetingWindowStarts
import Theorems.hex_fc.hex_17.Thm_SquareMaximality_Windows_mem_rightBoundaryRun
attribute [local simp] SquareMaximality.Windows.mem_line
attribute [local simp] SquareMaximality.Windows.mem_window
attribute [local simp] SquareMaximality.Windows.mem_validWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_meetingWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_rightBoundaryRun

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows
namespace SquareMaximality.Windows
theorem _root_.solution {L a : ℕ} {B : Finset ℕ} :
    a ∈ internalRunStarts L B ↔
      a ≤ L ∧ 0 < a ∧ a ∈ B ∧ a - 1 ∉ B ∧ a ∉ rightBoundaryRun L B := by
  simp [internalRunStarts]
end SquareMaximality.Windows
