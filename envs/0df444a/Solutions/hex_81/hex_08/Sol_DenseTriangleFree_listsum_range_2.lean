-- Prove2me | solution 2 for DenseTriangleFree.listsum_range
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:30.925803+00:00
-- url     : https://prove2.me/submissions/095b68b3-fa3e-4f63-9235-3c3e1ae0f263

module
public import Mathlib
public import Definitions.hex_5a.hex_bc.Def_JinLib_Grotzsch
public import Definitions.hex_a7.hex_d9.Def_JinLib_Heavy
set_option autoImplicit true
@[expose] public section
public section
open DenseTriangleFree
open SimpleGraph
theorem solution (n : ℕ) (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
