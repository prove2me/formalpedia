-- Prove2me | solution 2 for QEC.Coding.FiberBundle.multipleRotation_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.775335+00:00
-- url     : https://prove2.me/submissions/6d3fa57e-e88d-4291-ba91-7a74cc15fa3d

import Definitions.hex_b9.hex_a8.Def_QEC_Coding_QLDPC_SourceValidity
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_9d.hex_63.Def_QEC_Coding_FiberBundle_Core
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle
universe u
theorem solution
    (ell : Nat) [NeZero ell] (k : Fin ell) :
    multipleRotation ell k = (k.val * ell : Nat) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
