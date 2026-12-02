-- Prove2me | solution 1 for SquareMaximality.Windows.mem_intervalComponent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:09:57.98216+00:00
-- url     : https://prove2.me/submissions/bfb87ef2-621e-41d5-a598-0ccc0614221e

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Theorems.hex_23.hex_b9.Thm_SquareMaximality_Windows_mem_line
import Theorems.hex_a3.hex_bf.Thm_SquareMaximality_Windows_mem_window
import Theorems.hex_80.hex_b6.Thm_SquareMaximality_Windows_mem_validWindowStarts
import Theorems.hex_7a.hex_82.Thm_SquareMaximality_Windows_mem_meetingWindowStarts
import Theorems.hex_fc.hex_17.Thm_SquareMaximality_Windows_mem_rightBoundaryRun
import Theorems.hex_66.hex_93.Thm_SquareMaximality_Windows_mem_internalRunStarts
attribute [local simp] SquareMaximality.Windows.mem_line
attribute [local simp] SquareMaximality.Windows.mem_window
attribute [local simp] SquareMaximality.Windows.mem_validWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_meetingWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_rightBoundaryRun
attribute [local simp] SquareMaximality.Windows.mem_internalRunStarts

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows
namespace SquareMaximality.Windows
theorem _root_.solution {L a x : ℕ} {B : Finset ℕ} :
    x ∈ intervalComponent L B a ↔
      a ≤ x ∧ x ≤ L ∧ Finset.Icc a x ⊆ B := by
  simp only [intervalComponent, Finset.mem_filter, Finset.mem_Icc]
  tauto
end SquareMaximality.Windows
