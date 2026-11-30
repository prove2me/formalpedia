-- Prove2me | solution 1 for E607.collinearSym
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:31:32.971185+00:00
-- url     : https://prove2.me/submissions/e7c5d80c-2efd-4134-bfaa-f9ed14e87c29

module
public import Mathlib
public import Definitions.hex_ea.hex_de.Def_Erdos607_Solution

set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open E607
namespace E607
theorem _root_.solution (p q r : ℝ × ℝ) : collinear p q r ↔ collinear r q p := by
  simp only [collinear]
  constructor <;> intro h <;> ring_nf at h ⊢ <;> linarith
end E607
