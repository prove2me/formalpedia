-- Prove2me | solution 2 for Auto.continuous_rdiag
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:57:38.600488+00:00
-- url     : https://prove2.me/submissions/d7428c28-6843-4889-b4f4-7347f7b3c0ad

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
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [TopologicalSpace X]
omit [Fintype ι]
theorem solution {f : X → ι → ℝ} (hf : ∀ i, Continuous fun x => f x i) :
    Continuous fun x => rdiag (f x) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold rdiag; first | fun_prop | continuity | measurability | simp_all | aesop)
