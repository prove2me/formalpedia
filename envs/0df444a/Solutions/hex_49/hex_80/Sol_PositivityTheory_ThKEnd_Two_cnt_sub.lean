-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.cnt_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:09:21.498651+00:00
-- url     : https://prove2.me/submissions/1bf5c27a-c369-4ed6-8141-c7bfdd9460ae

import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Definitions.hex_50.hex_5b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugateSubgroup
import Definitions.hex_e0.hex_de.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StageSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory
variable {G B : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] {Γ S A : Subgroup G}
namespace PositivityTheory.ThKEnd.Two
theorem _root_.solution [Countable Γ] [DiscreteTopology Γ] (S : Subgroup G) : Countable (Γ.subgroupOf S) ∧ DiscreteTopology (Γ.subgroupOf S) := by
  let j : Γ.subgroupOf S → Γ := fun γ => ⟨γ.1.1, γ.2⟩
  have ji : Function.Injective j := fun a b h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
  exact ⟨ji.countable, DiscreteTopology.of_continuous_injective ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) ji⟩
end PositivityTheory.ThKEnd.Two
