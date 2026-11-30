-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_smul_mem_integralCore_3bf142707e10
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:12:40.712856+00:00
-- url     : https://prove2.me/submissions/7524e400-0e2c-4c9e-9701-26de6acd4972

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain GroundTheory.Automorphic
  GroundTheory.Global
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
theorem _root_.solution {u : ι → FinAdele K ⊗[K] E} (hu : u ∈ integralCore ι b) (β : 𝓞 E) :
    ((1 : FinAdele K) ⊗ₜ[K] (β : E)) • u ∈ integralCore ι b := by
  intro β'
  rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have := hu (β' * β)
  rwa [RingOfIntegers.coe_eq_algebraMap, map_mul] at this
end GroundTheory.Heights₂.Heights.FiniteCovolume
