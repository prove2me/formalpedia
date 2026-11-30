-- Prove2me | solution 1 for GroundTheory.ProfCoh.isTgLift_cocycleOneApplyG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:59:34.893228+00:00
-- url     : https://prove2.me/submissions/6e91e7cd-b78d-4675-8583-09a551db38f0

import Mathlib
import Definitions.hex_81.hex_df.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Transgression
import Definitions.hex_4f.hex_85.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_FiveTerm
import Theorems.hex_d2.hex_0f.Thm_GroundTheory_ProfCoh_coe_cohomologyResInv_apply
import Theorems.hex_00.hex_10.Thm_GroundTheory_ProfCoh_cocycleOneApply_cocyclesMapAlong
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_ed.hex_a6.Thm_GroundTheory_ProfCoh_cocycleOneApplyG_mul
import Theorems.hex_1d.hex_7b.Thm_GroundTheory_ProfCoh_cocycle_one_apply_one
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.coe_restrictionInv_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply


attribute [local simp] GroundTheory.ProfCoh.coe_cohomologyResInv_apply

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution (y : cocycles A 1) :
    IsTgLift A N (cocycleOneApply A N ((cocyclesMapAlong N.subtype (continuous_subgroup_subtype N)
      (𝟙 _) 1).hom y)) (cocycleOneApplyG A y) where
  map_one := cocycle_one_apply_one A (iCycles_d_apply _ 1 2 y)
  mul_right g n := by
    rw [cocycleOneApply_cocyclesMapAlong, cocycleOneApplyG_mul]
  conj h n := by
    rw [cocycleOneApply_cocyclesMapAlong, cocycleOneApply_cocyclesMapAlong]
    have e : h * (GroundTheory.GroupCoh.conjHom N h n : G) = n * h := by
      simp only [GroundTheory.GroupCoh.coe_conjHom_apply]; group
    have h1 := cocycleOneApplyG_mul A y h (GroundTheory.GroupCoh.conjHom N h n)
    rw [e, cocycleOneApplyG_mul A y n h] at h1
    rw [show A.ρ h (cocycleOneApplyG A y (GroundTheory.GroupCoh.conjHom N h n)) =
      cocycleOneApplyG A y n + A.ρ n (cocycleOneApplyG A y h) - cocycleOneApplyG A y h by
        rw [h1]; abel]
    abel
end GroundTheory.ProfCoh
