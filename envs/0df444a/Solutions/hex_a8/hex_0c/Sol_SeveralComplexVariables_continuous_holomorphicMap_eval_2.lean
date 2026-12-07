-- Prove2me | solution 2 for SeveralComplexVariables.continuous_holomorphicMap_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:54:44.65807+00:00
-- url     : https://prove2.me/submissions/7c509249-5b2c-45ce-a8f8-a9ac1b95987e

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
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
