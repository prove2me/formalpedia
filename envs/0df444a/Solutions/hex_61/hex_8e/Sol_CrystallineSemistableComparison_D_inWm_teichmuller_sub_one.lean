-- Prove2me | solution 1 for CrystallineSemistableComparison.D.inWm_teichmuller_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:31:34.891485+00:00
-- url     : https://prove2.me/submissions/92d7d9ee-7bb8-495d-9d25-a12bb41a4a98

import Mathlib
import Definitions.hex_f6.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesAcrZero
import Definitions.hex_1e.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ForD
import Definitions.hex_8f.hex_7e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_InWmTeichmullerSubOne
import Theorems.hex_48.hex_45.Thm_CrystallineSemistableComparison_D_inWm_iff
import Theorems.hex_fc.hex_c6.Thm_CrystallineSemistableComparison_D_isLocalRing_Ob
import Theorems.hex_fc.hex_bf.Thm_GroundTheory_PAdicHodge_AInf_map_teichmuller


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.D
variable (l : ℕ) [Fact l.Prime]
namespace CrystallineSemistableComparison.D
theorem _root_.solution (h : ObFacts l) (x : Ob l) (hx : ¬ IsUnit (x - 1)) :
    InWm l (WittVector.teichmuller l x - 1) := by
  have := isLocalRing_Ob l h
  have e : IsLocalRing.residue (Ob l) x = 1 := by
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue (Ob l)), ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact hx
  rw [inWm_iff, map_sub, WittVector.map_teichmuller, e, map_one, map_one, sub_self]
end CrystallineSemistableComparison.D
