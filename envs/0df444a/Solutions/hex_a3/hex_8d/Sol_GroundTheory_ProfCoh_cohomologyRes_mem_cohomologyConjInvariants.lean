-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyRes_mem_cohomologyConjInvariants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:37:37.281136+00:00
-- url     : https://prove2.me/submissions/3adef74a-b75b-496b-88a2-4ab86221c779

import Mathlib
import Definitions.hex_b2.hex_87.Def_GroundTheory_TateCohomology_ConjAction
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
import Theorems.hex_02.hex_4a.Thm_P2M_GroundTheory_ProfCoh_cohomologyConj___eq_iff_b9938274b86e
import Theorems.hex_ed.hex_a6.Thm_GroundTheory_ProfCoh_cocycleOneApplyG_mul
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution (h : cohomology A 1) :
    (cohomologyRes A N 1).hom h ∈ cohomologyConjInvariants A N 1 := by
  obtain ⟨y, rfl⟩ := homologyπ_surjective (cochainsComplex A) 1 h
  intro g
  rw [cohomologyRes, cohomologyMapAlong]
  erw [homologyMap_homologyπ_apply]
  refine (cohomologyConj_π_eq_iff A N _ g).2 ⟨cocycleOneApplyG A y g, fun n => ?_⟩
  have hY : ∀ n : N, cocycleOneApply A N ((cocyclesMapAlong N.subtype
      (continuous_subgroup_subtype N) (𝟙 _) 1).hom y) n = cocycleOneApplyG A y n := fun n => by
    simp only [cocycleOneApply, cocyclesMapAlong, iCycles_cyclesMap_apply]
    rfl
  rw [hY, hY]
  have e : (g : G) * (GroundTheory.GroupCoh.conjHom N g n : G) = n * g := by simp; group
  have h1 := cocycleOneApplyG_mul A y g (GroundTheory.GroupCoh.conjHom N g n)
  rw [e, cocycleOneApplyG_mul A y n g] at h1
  have h2 : A.ρ g (cocycleOneApplyG A y (GroundTheory.GroupCoh.conjHom N g n)) =
      cocycleOneApplyG A y n + A.ρ n (cocycleOneApplyG A y g) - cocycleOneApplyG A y g := by
    rw [h1]
    abel
  rw [h2]
  abel
end GroundTheory.ProfCoh
