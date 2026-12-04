-- Prove2me | solution 1 for PositivityTheory.ThKG.LocalRamifiedLeviRestriction.cs_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:05:30.932767+00:00
-- url     : https://prove2.me/submissions/2ab41ba0-1636-414b-9a8b-2b436639a2c6

import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_b4.hex_94.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ExistsInvar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open GlobalTheory.WeilM Filter Topology ValuativeRel Matrix PositivityTheory.KCo
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]
namespace PositivityTheory.ThKG.LocalRamifiedLeviRestriction
theorem _root_.solution {H : AddSubgroup V} {x y : V} (h : cs H x y ≠ 0) : y - x ∈ H := by
  by_contra h'
  exact h (Set.indicator_of_notMem (s := {y | y - x ∈ H}) h' _)
end PositivityTheory.ThKG.LocalRamifiedLeviRestriction
