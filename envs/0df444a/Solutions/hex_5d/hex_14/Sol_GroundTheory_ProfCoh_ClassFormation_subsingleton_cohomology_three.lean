-- Prove2me | solution 1 for GroundTheory.ProfCoh.ClassFormation.subsingleton_cohomology_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:07:07.83572+00:00
-- url     : https://prove2.me/submissions/3b9dc95e-b99b-4218-91e5-30b3e1dd6c9f

import Mathlib
import Definitions.hex_73.hex_7a.Def_GroundTheory_ProfiniteCohomology_ClassFormations
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Definitions.hex_c3.hex_80.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_TateThree
import Definitions.hex_72.hex_6f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_FormationThree
import Theorems.hex_e5.hex_76.Thm_GroundTheory_ProfCoh_ClassFormation_subsingleton_groupCohomology_three_quot
import Theorems.hex_ff.hex_a9.Thm_GroundTheory_ProfCoh_exists_inflation_eq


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
open CategoryTheory Limits
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
variable {C : Rep.{0} (ULift.{0} ℤ) G} [IsDiscreteRep C] (F : ClassFormation C)
include F
namespace GroundTheory.ProfCoh
namespace ClassFormation
theorem _root_.solution (U : OpenSubgroup G) :
    Subsingleton (cohomology (Rep.res (U : Subgroup G).subtype C) 3) := by
  have h0 : ∀ z : cohomology (Rep.res (U : Subgroup G).subtype C) 3, z = 0 := fun z => by
    obtain ⟨W, w, rfl⟩ := exists_inflation_eq (Rep.res (U : Subgroup G).subtype C) 3 z
    have := F.subsingleton_groupCohomology_three_quot U (W : Subgroup (U : Subgroup G)) W.isOpen
    rw [Subsingleton.elim w 0, map_zero]
  exact ⟨fun x y => by rw [h0 x, h0 y]⟩
end ClassFormation
end GroundTheory.ProfCoh
