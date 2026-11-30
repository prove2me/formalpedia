-- Prove2me | solution 1 for GroundTheory.Automorphic.UnitaryRep.ccToL1_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:00:52.52883+00:00
-- url     : https://prove2.me/submissions/7df81293-8b6f-48cb-91e2-a272200be464

import Mathlib
import Definitions.hex_8b.hex_f7.Def_GroundTheory_AutomorphicForms_TraceFormulaCompact
import Definitions.hex_37.hex_33.Def_GroundTheory_AutomorphicForms_CompactFormulaSums
import Theorems.hex_7c.hex_6f.Thm_GroundTheory_Automorphic_UnitaryRep_ccToL1_add
import Theorems.hex_e9.hex_37.Thm_GroundTheory_Automorphic_UnitaryRep_ccToL1_zero
import Theorems.hex_a6.hex_e8.Thm_GroundTheory_Automorphic_RightCosetSpace_conjOrbitFun_mk
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.conjOrbitFun_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply



set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.UnitaryRep
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
namespace GroundTheory.Automorphic.UnitaryRep
theorem _root_.solution {ι : Type*} (s : Finset ι) (f : ι → CompactlySupportedContinuousMap G ℂ) :
    ccToL1 μ (∑ i ∈ s, f i) = ∑ i ∈ s, ccToL1 μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ccToL1_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ccToL1_add, ih]
end GroundTheory.Automorphic.UnitaryRep
