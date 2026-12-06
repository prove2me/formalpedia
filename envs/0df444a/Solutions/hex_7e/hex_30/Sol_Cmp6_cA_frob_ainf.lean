-- Prove2me | solution 1 for Cmp6.cA_frob_ainf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:22:20.198524+00:00
-- url     : https://prove2.me/submissions/b54edfec-b839-4aff-95e2-57f1bff15077

import Mathlib
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_53.hex_fe.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_AinfAlgebraMaps_CAAlgebraMapGOC
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_67.hex_c3.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_CAFrobAinf
import Theorems.hex_48.hex_5c.Thm_Cmp6_cA_algebraMap
import Theorems.hex_0f.hex_b9.Thm_PositivityTheory_LocInh_frob_phi_ainfMap
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap



set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Cmp6
variable (l : ℕ) [Fact l.Prime]
namespace Cmp6
theorem _root_.solution (w : Reformulated.AutPerF.Ainf l (OC l)) :
    cA l (Reformulated.AutPerF.Acris.frob l (OC l) (algebraMap (Reformulated.AutPerF.Ainf l (OC l)) (Reformulated.AutPerF.Acris l (OC l)) w)) =
      ACris.phi ℂ_[l] l (cA l (algebraMap (Reformulated.AutPerF.Ainf l (OC l)) (Reformulated.AutPerF.Acris l (OC l)) w)) := by
  rw [Reformulated.AutPerF.Acris.frob_algebraMap, cA_algebraMap, cA_algebraMap]
  exact PositivityTheory.LocInh.frob_phi_ainfMap w
end Cmp6
