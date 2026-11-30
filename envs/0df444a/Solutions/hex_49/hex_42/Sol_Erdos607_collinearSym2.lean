-- Prove2me | solution 1 for Erdos607.collinearSym2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:18:52.87506+00:00
-- url     : https://prove2.me/submissions/cf4120ab-eef9-411e-b8ee-46489d74b313

module
public import Mathlib
public import Definitions.hex_e4.hex_e8.Def_Erdos607_Proof

set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open Erdos607
namespace Erdos607
theorem _root_.solution (p q r : ℝ × ℝ) : collinear p q r ↔ collinear q p r := by
  simp only [collinear]
  constructor <;> intro h <;> ring_nf at h ⊢ <;> linarith
end Erdos607
