-- Prove2me | solution 2 for QEC.Coding.f1024SelectedCoordinates_apply_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:47:58.748067+00:00
-- url     : https://prove2.me/submissions/eb6cdcc3-0a23-4165-beb1-9459f00c7292

import Definitions.hex_ae.hex_08.Def_QEC_Coding_QuditQubitConversion_FiniteField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic
import Definitions.hex_59.hex_d7.Def_QEC_Coding_QuditQubitConversion_SelfDualBasis
set_option autoImplicit false
open Polynomial
open scoped Matrix
open QEC QEC.Coding
theorem solution (c : Fin 10 → ZMod 2) :
    f1024SelectedCoordinates (f1024SelectedCoordinates.symm c) = c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
