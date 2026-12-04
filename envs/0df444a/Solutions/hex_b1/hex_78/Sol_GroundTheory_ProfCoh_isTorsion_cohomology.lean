-- Prove2me | solution 1 for GroundTheory.ProfCoh.isTorsion_cohomology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:04:19.014549+00:00
-- url     : https://prove2.me/submissions/e43e3681-2ffa-4866-b099-f830977d019e

import Mathlib
import Definitions.hex_c1.hex_65.Def_GroundTheory_ProfiniteCohomology_ColimitDefs
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_ed.hex_d8.Def_GroundTheory_ProfiniteCohomology_DiscreteModules_IsDiscreteRepIffForallExistsOpenNormalSubgroup
import Definitions.hex_41.hex_97.Def_GroundTheory_TateCohomology_Annihilation
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Theorems.hex_6b.hex_98.Thm_GroundTheory_ProfCoh_exists_card_smul_eq_zero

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
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) : IsAddTorsion (cohomology A n) :=
  fun x => by
    obtain ⟨U, hU⟩ := exists_card_smul_eq_zero A (Nat.one_le_iff_ne_zero.1 hn) x
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, Nat.card_pos, hU⟩
end GroundTheory.ProfCoh
