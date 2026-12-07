-- Prove2me | solution 2 for DenseTriangleFree.grotzschWt_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:11.730924+00:00
-- url     : https://prove2.me/submissions/ea5bd4b0-c9f2-479c-8f2d-577a5c72cf17

module
public import Mathlib
public import Definitions.hex_5a.hex_bc.Def_JinLib_Grotzsch
set_option autoImplicit true
@[expose] public section
public section
open DenseTriangleFree
theorem solution : ∑ i, grotzschWt i = 29 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
