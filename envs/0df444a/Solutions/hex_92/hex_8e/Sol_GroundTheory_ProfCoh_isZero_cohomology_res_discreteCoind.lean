-- Prove2me | solution 1 for GroundTheory.ProfCoh.isZero_cohomology_res_discreteCoind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:56:54.31047+00:00
-- url     : https://prove2.me/submissions/01634972-173f-4154-b2a9-bdbf24189bb7

import Mathlib
import Definitions.hex_ae.hex_c2.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Section
import Definitions.hex_8b.hex_fc.Def_GroundTheory_ProfiniteCohomology_CoinducedModules_Acyclic
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Theorems.hex_fd.hex_9d.Thm_GroundTheory_ProfCoh_exists_continuous_section
import Theorems.hex_a1.hex_1d.Thm_GroundTheory_ProfCoh_isZero_cohomology_discreteCoind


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
open CategoryTheory Filter Topology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] (X : Type u) [AddCommGroup X] [Module k X]
variable (N : Subgroup G) [N.Normal] {s : G ⧸ N → G} (hs : Continuous s)
  (hsec : ∀ c, (s c : G ⧸ N) = c)
variable [TotallyDisconnectedSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (hN : IsClosed (N : Set G)) (n : ℕ) :
    Limits.IsZero (cohomology (Rep.res N.subtype (discreteCoind k G X)) (n + 1)) := by
  obtain ⟨s, hs, hsec, -⟩ := exists_continuous_section N hN
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  exact (isZero_cohomology_discreteCoind k N (LocallyConstant (G ⧸ N) X) n).of_iso
    (cohomologyIsoOfIso (resDiscreteCoindIso X N hs hsec) (n + 1))
end GroundTheory.ProfCoh
