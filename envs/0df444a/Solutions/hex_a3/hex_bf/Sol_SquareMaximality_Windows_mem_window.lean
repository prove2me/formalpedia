-- Prove2me | solution 1 for SquareMaximality.Windows.mem_window
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:05:15.678798+00:00
-- url     : https://prove2.me/submissions/7fe43782-f96c-4e7a-94e0-c16a96f0c5cf

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Theorems.hex_23.hex_b9.Thm_SquareMaximality_Windows_mem_line
attribute [local simp] SquareMaximality.Windows.mem_line

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows
namespace SquareMaximality.Windows
theorem _root_.solution {t p x : ℕ} : x ∈ window t p ↔ t ≤ x ∧ x ≤ t + p := by
  simp [window]
end SquareMaximality.Windows
