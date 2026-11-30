-- Prove2me | solution 1 for SeveralComplexVariables.continuous_holomorphicRestrict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:41:56.531076+00:00
-- url     : https://prove2.me/submissions/b6500be6-40be-4565-be88-4aa91b3aba41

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
theorem _root_.solution {U V : TopologicalSpace.Opens (ι → ℂ)}
    (hVU : V ≤ U) : Continuous (holomorphicRestrict (F := F) hVU) := by
  apply Continuous.subtype_mk
  exact (ContinuousMap.continuous_precomp
    ⟨fun z : V => (⟨z, hVU z.property⟩ : U), continuous_subtype_val.subtype_mk _⟩).comp
      continuous_subtype_val
end SeveralComplexVariables
