-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.capS_le_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:15:31.689069+00:00
-- url     : https://prove2.me/submissions/7ce4fe92-b6d2-4409-98f8-b4edb1aa60c7

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution {ι : Type} [Fintype ι] (U : ι → ObjectProperty C) (i : ι) : capS U Finset.univ ≤ U i :=
  fun _ hT => hT i (Finset.mem_univ i)
end CrystallineSemistableComparison.Pb
