-- Prove2me | solution 2 for QEC.Coding.f1024SelectedCoordinates_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:12.071572+00:00
-- url     : https://prove2.me/submissions/01dd6ca8-7c9a-41f6-9526-d56f373442cc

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
theorem solution (x : F1024) :
    f1024SelectedCoordinates.symm (f1024SelectedCoordinates x) = x := by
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
  | (try unfold f1024SelectedCoordinates.symm; try unfold f1024SelectedCoordinates; first | rfl | simp_all | ring | omega | grind | aesop)
