-- Prove2me | solution 2 for Nock.FieldEmbedding.BoundedBy_atom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:12.257019+00:00
-- url     : https://prove2.me/submissions/43aaf320-7c5f-4923-85b1-1960da8b973a

module
public import Definitions.hex_63.hex_58.Def_LeanPool_PureNock_Reference
public import Mathlib.Data.ZMod.Basic
public import Definitions.hex_31.hex_77.Def_LeanPool_PureNock_ModularEval
set_option autoImplicit true
@[expose] public section
public section
open Nock Nock.FieldEmbedding
open Nock Nock.Noun
theorem solution {q n : ℕ} : BoundedBy q (.atom n) ↔ n < q := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
