-- Prove2me | solution 2 for P2M_Auto_continuous_gaussian__66693ed17080
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:45.716112+00:00
-- url     : https://prove2.me/submissions/12cee5d0-d95e-4253-920f-95c7d50444ef

module
public import Mathlib
public import Definitions.hex_68.hex_93.Def_Triangular_Defs
public import Definitions.hex_f5.hex_87.Def_Triangular_Auto_TriangularHT
set_option autoImplicit true
@[expose] public section
public section
public section
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal
open Matrix MeasureTheory Filter Topology
public section
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal
open Matrix MeasureTheory Filter Topology Real
open Auto
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem solution (σ : ℝ) : Continuous (gaussian σ) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold gaussian; first | fun_prop | continuity | measurability | simp_all | aesop)
