-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_smul_stdVec_mem_integralCore_47efaf74899f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:36:41.145558+00:00
-- url     : https://prove2.me/submissions/e66442c9-e753-417c-beb7-665753c033fb

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
import Theorems.hex_c4.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_isOpen_integralCore_072b0d64a350
import Theorems.hex_53.hex_e3.Thm_GroundTheory_Global_exists_forall_mul_mem_of_mem_nhds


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
theorem _root_.solution (a : ι × κ) :
    ∃ d : K, d ≠ 0 ∧ algebraMap K (FinAdele K) d • stdVec (FinAdele K) b a ∈ integralCore ι b := by
  have hW : {t : FinAdele K | t • stdVec (FinAdele K) b a ∈ integralCore ι b} ∈
      𝓝 (0 : FinAdele K) := by
    refine ((isOpen_integralCore b).preimage (continuous_id.smul continuous_const)).mem_nhds ?_
    show (0 : FinAdele K) • stdVec (FinAdele K) b a ∈ integralCore ι b
    rw [zero_smul]
    exact zero_mem _
  obtain ⟨d, hd0, hd⟩ := exists_forall_mul_mem_of_mem_nhds hW
  refine ⟨algebraMap (𝓞 K) K d, ?_, ?_⟩
  · rw [Ne, ← RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_zero_iff]
    exact hd0
  · have := hd 1 (one_mem _)
    rwa [mul_one] at this
end GroundTheory.Heights₂.Heights.FiniteCovolume
