-- Prove2me | solution 1 for GroundTheory.ProfCoh.isZero_groupCohomology_one_ideleClassRep_of_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:31:39.100629+00:00
-- url     : https://prove2.me/submissions/b75cb9fb-9ae8-4a91-9b35-c4507c3f1fa6

import Mathlib
import Definitions.hex_83.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelCyclic
import Definitions.hex_43.hex_4d.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderInfRes
import Definitions.hex_b7.hex_5b.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassEquivIdeleClassMapOfComm
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_59.hex_72.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelTower
import Theorems.hex_9f.hex_40.Thm_GroundTheory_ProfCoh_isZero_groupCohomology_one_classFixing
import Theorems.hex_6d.hex_f7.Thm_GroundTheory_GroupCoh_TateAcyclic_of_iso
import Theorems.hex_f1.hex_9a.Thm_GroundTheory_GroupCoh_range_inflation_eq_ker_restriction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory CategoryTheory.Limits GroundTheory.Global NumberField Module IntermediateField
variable (K F M : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Field M]
  [NumberField M] [Algebra K F] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
variable [Normal K F] [IsGalois K M]
variable {K F M}
omit [NumberField K]
namespace GroundTheory.ProfCoh
theorem _root_.solution
    (hF : IsZero (groupCohomology (ideleClassRep K F) 1))
    (hM : IsZero (groupCohomology (ideleClassRep F M) 1)) :
    IsZero (groupCohomology (ideleClassRep K M) 1) := by
  have hS := isZero_groupCohomology_one_classFixing K F M hM
  have hQ : IsZero (groupCohomology ((ideleClassRep K M).quotientToInvariants
      (galFixing K F M)) 1) := hF.of_iso (classQuotientCohomologyIso K F M 1).symm
  have hex := GroundTheory.GroupCoh.range_inflation_eq_ker_restriction (A := ideleClassRep K M)
    (S := galFixing K F M) one_ne_zero fun i hi hi1 => absurd hi1 (by omega)
  rw [ModuleCat.isZero_iff_subsingleton] at hS hQ ⊢
  have hzero : ∀ x : groupCohomology (ideleClassRep K M) 1, x = 0 := by
    intro x
    have hx : x ∈ LinearMap.ker
        (GroundTheory.GroupCoh.restriction (ideleClassRep K M) (galFixing K F M) 1).hom := by
      rw [LinearMap.mem_ker]
      exact Subsingleton.elim _ _
    rw [← hex] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [Subsingleton.elim y 0, map_zero]
  exact ⟨fun x y => by rw [hzero x, hzero y]⟩
end GroundTheory.ProfCoh
