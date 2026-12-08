-- Prove2me | solution 3 for SeveralComplexVariables.continuous_holomorphicMap_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:42:54.851566+00:00
-- url     : https://prove2.me/submissions/50d26f12-1353-466b-87fe-214d2fd7e411

module
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Definitions.hex_9d.hex_05.Def_SeveralComplexVariables_FunctionSpace
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Filter Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]
omit [CompleteSpace F]
theorem solution (U : TopologicalSpace.Opens (ι → ℂ)) (z : U) :
    Continuous (fun f : HolomorphicMap U F => f.val z) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold HolomorphicMap; try unfold f.val; first | fun_prop | continuity | measurability | simp_all | aesop)
