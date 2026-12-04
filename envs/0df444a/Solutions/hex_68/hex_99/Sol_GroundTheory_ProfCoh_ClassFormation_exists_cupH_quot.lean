-- Prove2me | solution 1 for GroundTheory.ProfCoh.ClassFormation.exists_cupH_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:47:04.140643+00:00
-- url     : https://prove2.me/submissions/382f2464-f012-413c-833f-4ff0f2d428f9

import Mathlib
import Definitions.hex_e5.hex_25.Def_GroundTheory_ProfiniteCohomology_ClassFormations_HighFinite
import Definitions.hex_72.hex_6f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_FormationThree
import Definitions.hex_29.hex_e6.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolDefs
import Definitions.hex_97.hex_cf.Def_GroundTheory_ProfiniteCohomology_CupProducts_GroupCohomology
import Definitions.hex_c9.hex_9f.Def_GroundTheory_ProfiniteCohomology_ClassFormations_SubsingletonCohomologyTopOfThreeLeInt
import Theorems.hex_cc.hex_6f.Thm_GroundTheory_GroupCoh_exists_cupH_of_tate
import Theorems.hex_4c.hex_d9.Thm_GroundTheory_ProfCoh_ClassFormationAt_tate_hypotheses
import Theorems.hex_a0.hex_86.Thm_GroundTheory_ProfCoh_ClassFormation_tate_hypotheses
import Theorems.hex_7c.hex_7a.Thm_GroundTheory_ProfCoh_PreClassFormation_tate_hypotheses
import Theorems.hex_0f.hex_42.Thm_GroundTheory_ProfCoh_exists_openSubgroup_subgroupOf_eq
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits MonoidalCategory groupCohomology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
variable {C : Rep.{0} ℤ G} [IsDiscreteRep C] (F : ClassFormation C)
include F
namespace GroundTheory.ProfCoh
namespace ClassFormation
theorem _root_.solution (U : OpenSubgroup G) (N : Subgroup (U : Subgroup G))
    [N.Normal] (hN : IsOpen (N : Set (U : Subgroup G))) (n : ℕ) [NeZero n]
    (w : groupCohomology ((Rep.res (U : Subgroup G).subtype C).quotientToInvariants N) (n + 2)) :
    ∃ (a : groupCohomology ((Rep.res (U : Subgroup G).subtype C).quotientToInvariants N) 2)
      (y : groupCohomology (Rep.trivial ℤ ((U : Subgroup G) ⧸ N) ℤ) n),
      (∃ m : ℕ, m ≠ 0 ∧ m • y = 0) ∧
        w = map (MonoidHom.id _) (ρ_ _).hom (n + 2) (GroundTheory.GroupCoh.cupH (add_comm 2 n) a y) := by
  obtain ⟨V, hVU, rfl⟩ := exists_openSubgroup_subgroupOf_eq U N hN
  have : ((V : Subgroup G).subgroupOf U).FiniteIndex :=
    finiteIndex_openSubgroup (⟨_, hN⟩ : OpenSubgroup (U : Subgroup G))
  have : Finite ((U : Subgroup G) ⧸ (V : Subgroup G).subgroupOf U) :=
    Subgroup.finite_quotient_of_finiteIndex
  let : Fintype ((U : Subgroup G) ⧸ (V : Subgroup G).subgroupOf U) := Fintype.ofFinite _
  exact ⟨_, GroundTheory.GroupCoh.exists_cupH_of_tate _ (F.groupFundamentalClass U V)
    (fun S => (F.tate_hypotheses hVU S).1) (fun S => (F.tate_hypotheses hVU S).2.1)
    (fun S => (F.tate_hypotheses hVU S).2.2) n w⟩
end ClassFormation
end GroundTheory.ProfCoh
