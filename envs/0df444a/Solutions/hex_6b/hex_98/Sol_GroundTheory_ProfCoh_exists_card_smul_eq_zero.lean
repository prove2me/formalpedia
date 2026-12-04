-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_card_smul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:46:16.254562+00:00
-- url     : https://prove2.me/submissions/37aa8d37-d644-4ee1-8339-361641efe92f

import Mathlib
import Definitions.hex_c1.hex_65.Def_GroundTheory_ProfiniteCohomology_ColimitDefs
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_ed.hex_d8.Def_GroundTheory_ProfiniteCohomology_DiscreteModules_IsDiscreteRepIffForallExistsOpenNormalSubgroup
import Definitions.hex_41.hex_97.Def_GroundTheory_TateCohomology_Annihilation
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Theorems.hex_2a.hex_ba.Thm_GroundTheory_ProfCoh_card_smul_groupCohomology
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
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A]
variable [CompactSpace G] [TotallyDisconnectedSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution {n : ℕ} (hn : n ≠ 0) (x : cohomology A n) :
    ∃ U : OpenNormalSubgroup G, Nat.card (G ⧸ (U : Subgroup G)) • x = 0 := by
  obtain ⟨U, y, rfl⟩ := exists_inflation_eq A n x
  have := Fintype.ofFinite (G ⧸ (U : Subgroup G))
  refine ⟨U, ?_⟩
  rw [Nat.card_eq_fintype_card, ← map_nsmul, card_smul_groupCohomology _ hn y, map_zero]
end GroundTheory.ProfCoh
