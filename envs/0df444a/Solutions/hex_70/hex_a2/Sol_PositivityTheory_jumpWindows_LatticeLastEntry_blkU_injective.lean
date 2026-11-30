-- Prove2me | solution 1 for PositivityTheory.jumpWindows.LatticeLastEntry.blkU_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:00:26.028134+00:00
-- url     : https://prove2.me/submissions/8dd4997a-2d57-4663-a16b-503b55792e6b

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Definitions.hex_30.hex_14.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_LatticeLastEntry
import Theorems.hex_eb.hex_63.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_blkU_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.LatticeLastEntry
open ValuativeRel
variable {R : Type} [CommRing R] {a m : ℕ}
namespace PositivityTheory.jumpWindows.LatticeLastEntry
theorem _root_.solution {r k : ℕ} : Function.Injective (blkU : (UnipotentBlockColumnIndex a r k → R) → GL (Fin a) R) := by
  intro y y' e
  funext t
  rw [← blkU_apply y t, ← blkU_apply y' t, e]
end PositivityTheory.jumpWindows.LatticeLastEntry
