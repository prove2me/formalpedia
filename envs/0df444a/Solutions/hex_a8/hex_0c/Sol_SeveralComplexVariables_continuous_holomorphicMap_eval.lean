-- Prove2me | solution 1 for SeveralComplexVariables.continuous_holomorphicMap_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:41:35.231053+00:00
-- url     : https://prove2.me/submissions/b4b9be9c-9205-43c9-ae21-ff614d808ef6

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
namespace SeveralComplexVariables
theorem _root_.solution (U : TopologicalSpace.Opens (ι → ℂ)) (z : U) :
    Continuous (fun f : HolomorphicMap U F => f.val z) :=
  (continuous_eval_const z).comp continuous_subtype_val
end SeveralComplexVariables
