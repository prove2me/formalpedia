-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh_fund__CD_qB_9533eb1de63a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:10:22.668676+00:00
-- url     : https://prove2.me/submissions/c2b9f872-a5c4-4c73-8082-5def63c37d23

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_3f.hex_f7.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FundIotaTANeZero
import Theorems.hex_cb.hex_a0.Thm_P2M_PositivityTheory_LocInh__CD_qB_8faee73605a6
import Theorems.hex_9d.hex_bc.Thm_PositivityTheory_LocInh_frob_oD_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution (q : ℚ_[l]) : ιCD l (qB l q) =
    algebraMap (Per6.BdRp l) (Per6.BdR l) (algebraMap ℚ_[l] (Per6.BdRp l) q) := by
  refine (ιCD_qB q).trans ?_
  rw [frob_oD_apply, AlgHom.commutes]
end PositivityTheory.LocInh
