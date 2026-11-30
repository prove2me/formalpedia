-- Prove2me | solution 1 for GroundTheory.ProfCoh.isTransgression_cohomologyRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:02:17.541552+00:00
-- url     : https://prove2.me/submissions/fcab95ff-2c53-4c26-85bb-ea049077ced4

import Mathlib
import Definitions.hex_81.hex_df.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Transgression
import Definitions.hex_4f.hex_85.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_FiveTerm
import Theorems.hex_d2.hex_0f.Thm_GroundTheory_ProfCoh_coe_cohomologyResInv_apply
import Theorems.hex_f7.hex_a3.Thm_P2M_GroundTheory_ProfCoh_cohomologyRes___2f72c55fde18
import Theorems.hex_98.hex_1c.Thm_GroundTheory_ProfCoh_isTgLift_cocycleOneApplyG
import Theorems.hex_fa.hex_8b.Thm_GroundTheory_ProfCoh_isLocallyConstant_cocycleOneApplyG
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_3a.hex_2e.Thm_GroundTheory_ProfCoh_cocycleOf_eq_iff
import Theorems.hex_ed.hex_a6.Thm_GroundTheory_ProfCoh_cocycleOneApplyG_mul
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_fe.hex_92.Thm_GroundTheory_ProfCoh_tgCochain_d
import Theorems.hex_29.hex_3d.Thm_P2M_GroundTheory_ProfCoh_homology__surjective_f0458ff33caf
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
theorem _root_.solution (h : cohomology A 1) :
    IsTransgression A N ((cohomologyRes A N 1).hom h) 0 := by
  obtain ⟨y, rfl⟩ := homologyπ_surjective (cochainsComplex A) 1 h
  refine ⟨_, _, isTgLift_cocycleOneApplyG A N y, isLocallyConstant_cocycleOneApplyG A y,
    (cohomologyRes_π A N y).symm, ?_⟩
  have h0 : cocycleOf 2 (tgCochain (isCocycleOne_cocycleOneApply A N _)
      (isTgLift_cocycleOneApplyG A N y) (isLocallyConstant_cocycleOneApplyG A y))
      (tgCochain_d _ _ _) = 0 := by
    rw [cocycleOf_eq_iff, map_zero]
    apply Subtype.ext
    funext c
    apply Subtype.ext
    change (0 : A) = A.ρ _ (cocycleOneApplyG A y _) - cocycleOneApplyG A y _ +
      cocycleOneApplyG A y _
    rw [cocycleOneApplyG_mul]
    abel
  simp only [tgClass, h0, map_zero]
end GroundTheory.ProfCoh
