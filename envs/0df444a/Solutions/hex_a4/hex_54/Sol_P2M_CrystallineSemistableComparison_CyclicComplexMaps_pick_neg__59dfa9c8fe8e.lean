-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_CyclicComplexMaps_pick_neg__59dfa9c8fe8e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:41:26.776606+00:00
-- url     : https://prove2.me/submissions/937ed382-f210-4a79-b52b-a35ea6a7353e

import Mathlib
import Definitions.hex_d6.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BockOf
import Definitions.hex_7f.hex_85.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_ReductionLemmas
import Definitions.hex_3f.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_PickNeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open CrystallineSemistableComparison
open GlobalTheory.EtC
open CrystallineSemistableComparison.CyclicComplexMaps
namespace CrystallineSemistableComparison.CyclicComplexMaps
theorem _root_.solution {α : Type*} [Zero α] {P : α → Prop} (h : ¬ ∃ a, P a) : pick P = 0 := by
  unfold pick
  exact dif_neg h
end CrystallineSemistableComparison.CyclicComplexMaps
