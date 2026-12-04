-- Prove2me | solution 1 for CrystallineSemistableComparison.limOne_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:39:48.765139+00:00
-- url     : https://prove2.me/submissions/034a0dcc-37e7-4564-afeb-06601cbe1466

import Mathlib
import Definitions.hex_e7.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_IsCrystallineChernClassLimit
import Definitions.hex_68.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_CupAbs
import Definitions.hex_1a.hex_5c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_OmCup
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_74.hex_c3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_LimOneEx
import Theorems.hex_13.hex_fb.Thm_CrystallineSemistableComparison_CupAbs_om_one
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open CategoryTheory TensorProduct
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison
theorem _root_.solution (r : Res l K) (M : Model l K) : ∃ x, Pb.LimOne r M x :=
  ⟨⟨fun m => CH.oneH (Wc.OA l (B.schFn M.p) r.ρ m),
    fun m => CupAbs.om_one (Wc.redM l (B.schFn M.p) r.ρ m) (RingHom.id _) (Wc.red_mk l r.k m)⟩, fun _ => rfl⟩
end CrystallineSemistableComparison
