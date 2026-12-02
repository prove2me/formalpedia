-- Prove2me | solution 1 for SquareMaximality.Windows.mem_validWindowStarts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:06:12.308747+00:00
-- url     : https://prove2.me/submissions/9d1c6a56-2c0f-4bd5-80d6-3d9cc3924436

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Theorems.hex_23.hex_b9.Thm_SquareMaximality_Windows_mem_line
import Theorems.hex_a3.hex_bf.Thm_SquareMaximality_Windows_mem_window
attribute [local simp] SquareMaximality.Windows.mem_line
attribute [local simp] SquareMaximality.Windows.mem_window

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows
namespace SquareMaximality.Windows
theorem _root_.solution {L p t : ℕ} :
    t ∈ validWindowStarts L p ↔ t + p ≤ L := by
  simp only [validWindowStarts, Finset.mem_filter, mem_line]
  omega
end SquareMaximality.Windows
