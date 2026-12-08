-- Prove2me | solution 3 for QEC.Coding.f1024SelectedCoordinates_apply_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:22.331219+00:00
-- url     : https://prove2.me/submissions/5ffeaebf-da44-43dd-96b5-c724a9779169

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold f1024SelectedCoordinates; try unfold f1024SelectedCoordinates.symm; first | rfl | omega | ring | norm_num | simp_all | grind)
