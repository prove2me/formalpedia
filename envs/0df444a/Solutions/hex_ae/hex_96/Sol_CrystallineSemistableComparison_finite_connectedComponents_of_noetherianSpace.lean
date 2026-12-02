-- Prove2me | solution 1 for CrystallineSemistableComparison.finite_connectedComponents_of_noetherianSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:41:39.258193+00:00
-- url     : https://prove2.me/submissions/fd8c137f-a269-46ac-b1ec-fd82e44f9764

import Mathlib
import Definitions.hex_a2.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtProps
import Definitions.hex_1f.hex_2a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_IsOpenConnectedComponentOfNoetherianSpace
import Theorems.hex_91.hex_2c.Thm_CrystallineSemistableComparison_isOpen_connectedComponent_of_noetherianSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open CrystallineSemistableComparison
namespace CrystallineSemistableComparison
theorem _root_.solution (X : Type*) [TopologicalSpace X] [NoetherianSpace X] :
    Finite (_root_.ConnectedComponents X) := by
  have : DiscreteTopology (_root_.ConnectedComponents X) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [← ConnectedComponents.isQuotientMap_coe.isOpen_preimage, connectedComponents_preimage_singleton]
    exact isOpen_connectedComponent_of_noetherianSpace x
  have : CompactSpace (_root_.ConnectedComponents X) := inferInstance
  exact finite_of_compact_of_discrete
end CrystallineSemistableComparison
