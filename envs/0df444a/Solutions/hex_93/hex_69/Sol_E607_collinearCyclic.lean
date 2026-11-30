-- Prove2me | solution 1 for E607.collinearCyclic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:24:37.932779+00:00
-- url     : https://prove2.me/submissions/59af13a8-3203-404a-a493-732038f4361c

module
public import Mathlib
public import Definitions.hex_ea.hex_de.Def_Erdos607_Solution

set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open E607
namespace E607
theorem _root_.solution (p x y : ℝ × ℝ) : collinear p x y ↔ collinear x y p := by
  simp only [collinear]
  constructor <;> intro h <;> ring_nf at h ⊢ <;> linarith
end E607
