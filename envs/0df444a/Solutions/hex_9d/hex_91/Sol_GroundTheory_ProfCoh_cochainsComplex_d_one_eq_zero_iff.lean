-- Prove2me | solution 1 for GroundTheory.ProfCoh.cochainsComplex_d_one_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:33:35.029154+00:00
-- url     : https://prove2.me/submissions/585f0566-a9b4-46f9-aa71-f49ecb5c7d2c

import Mathlib
import Definitions.hex_b2.hex_87.Def_GroundTheory_TateCohomology_ConjAction
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
import Theorems.hex_19.hex_dc.Thm_GroundTheory_ProfCoh_cochainsComplex_d_one_apply
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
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
variable (A : Rep.{u} k G) [IsDiscreteRep A]
namespace GroundTheory.ProfCoh
theorem _root_.solution (f : locallyConstantCochains A 1) :
    ((cochainsComplex A).d 1 2).hom f = 0 ↔
      ∀ g h : G, f.1 (fun _ => g * h) = f.1 (fun _ => g) + A.ρ g (f.1 fun _ => h) := by
  constructor
  · intro hf g h
    have := congrArg (fun c : locallyConstantCochains A 2 => c.1 ![g, h]) hf
    simp only [cochainsComplex_d_one_apply] at this
    change A.ρ g (f.1 fun _ => h) - f.1 (fun _ => g * h) + f.1 (fun _ => g) = 0 at this
    rw [← sub_eq_zero, ← neg_eq_zero, ← this]
    abel
  · intro hf
    apply Subtype.ext
    funext x
    rw [cochainsComplex_d_one_apply, hf]
    change _ = (0 : A)
    abel
end GroundTheory.ProfCoh
