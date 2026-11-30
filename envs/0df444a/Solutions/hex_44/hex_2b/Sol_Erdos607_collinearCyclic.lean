-- Prove2me | solution 1 for Erdos607.collinearCyclic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:18:54.908315+00:00
-- url     : https://prove2.me/submissions/f178d216-d6b3-408d-8fa7-598f917ddbe7

module
public import Mathlib
public import Definitions.hex_e4.hex_e8.Def_Erdos607_Proof

set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open Erdos607
namespace Erdos607
theorem _root_.solution (p x y : ℝ × ℝ) : collinear p x y ↔ collinear x y p := by
  simp only [collinear]
  constructor <;> intro h <;> ring_nf at h ⊢ <;> linarith
end Erdos607
