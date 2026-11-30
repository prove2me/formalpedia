-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.Disc.countable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:23:56.876052+00:00
-- url     : https://prove2.me/submissions/0a55c343-7fa4-4c7c-b1d5-8f0648e35363

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_6b.hex_a7.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ParabolicSubgroupDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set
open scoped ENNReal Pointwise
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
namespace CompanionTheory.D.gk.RF
namespace Disc
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
    {Λ : Subgroup G} (h : Disc Λ) : Countable Λ := by
  have : (Λ : Set G).Countable := by
    have e : (Λ : Set G) = ⋃ n, compactCovering G n ∩ Λ := by rw [← iUnion_inter, iUnion_compactCovering, univ_inter]
    rw [e]
    exact countable_iUnion fun n => (h _ (isCompact_compactCovering G n)).countable
  exact this.to_subtype
end Disc
end CompanionTheory.D.gk.RF
