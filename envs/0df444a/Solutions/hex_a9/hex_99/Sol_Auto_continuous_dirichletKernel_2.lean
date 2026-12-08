-- Prove2me | solution 2 for Auto.continuous_dirichletKernel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:10:18.795033+00:00
-- url     : https://prove2.me/submissions/86af8370-4017-4df4-bc74-87622a2bc7d8

module
public import Definitions.hex_f5.hex_87.Def_Triangular_Auto_TriangularHT
public import Definitions.hex_a3.hex_a7.Def_Triangular_Auto_Carleson
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal Convolution
noncomputable section
open Real
theorem solution (N : ℕ) : Continuous (dirichletKernel N) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold dirichletKernel; first | fun_prop | continuity | measurability | simp_all | aesop)
