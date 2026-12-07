-- Prove2me | solution 2 for Auto.continuous_re_trace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:55:17.231494+00:00
-- url     : https://prove2.me/submissions/674eb220-773c-4d5f-8e04-5906e76f2d88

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
omit [Fintype ι] [DecidableEq ι]
theorem solution {κ : Type*} [Fintype κ] {M : X → Matrix κ κ ℂ} (hM : Continuous M) :
    Continuous fun x => (M x).trace.re := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
