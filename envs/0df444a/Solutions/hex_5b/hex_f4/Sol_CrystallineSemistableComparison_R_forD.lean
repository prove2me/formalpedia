-- Prove2me | solution 1 for CrystallineSemistableComparison.R.forD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:48:54.62077+00:00
-- url     : https://prove2.me/submissions/34295c04-38df-4f5c-8b13-07ed15d54be1

import Mathlib
import Definitions.hex_80.hex_67.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_FiltrationSpanDividedPowers
import Definitions.hex_7c.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_AcrisModLBaseChange
import Definitions.hex_1e.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ForD
import Theorems.hex_13.hex_b2.Thm_CrystallineSemistableComparison_PAlg_sharpMap_coeff
import Theorems.hex_c4.hex_18.Thm_CrystallineSemistableComparison_RL_acris_mod_l_base_change
import Theorems.hex_7b.hex_26.Thm_CrystallineSemistableComparison_RL_d_ob
import Theorems.hex_02.hex_72.Thm_CrystallineSemistableComparison_RL_d_seq
import Theorems.hex_34.hex_2d.Thm_CrystallineSemistableComparison_RL_gr
import Theorems.hex_b9.hex_81.Thm_CrystallineSemistableComparison_RL_u_mod
import Theorems.hex_cb.hex_48.Thm_CrystallineSemistableComparison_RL_u_tf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CrystallineSemistableComparison.PAlg
namespace CrystallineSemistableComparison.R
theorem _root_.solution (l : ℕ) [Fact l.Prime] : CrystallineSemistableComparison.D.RIn l :=
  ⟨RL.d_ob l, RL.acris_mod_l_base_change l, RL.d_seq l, fun A => ⟨(RL.u_tf A).1, fun x => by
    rw [← (RL.u_mod A).2, RingHom.mem_ker, sharpMap_coeff, Ideal.Quotient.eq_zero_iff_mem, pow_one]⟩, fun A n r => RL.gr A n r⟩
end CrystallineSemistableComparison.R
