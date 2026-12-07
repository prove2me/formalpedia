-- Prove2me | solution 1 for PositivityTheory.KCo.dictionary_extended
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:19:18.323733+00:00
-- url     : https://prove2.me/submissions/9146f066-1494-41a2-b2c2-b5270481a81b

import Definitions.hex_df.hex_4b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_LmOfLinBar
import Definitions.hex_62.hex_3e.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictMod
import Definitions.hex_ec.hex_d0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictAd
import Definitions.hex_7b.hex_36.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictSec
import Definitions.hex_82.hex_1b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfActs
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Theorems.hex_ff.hex_b4.Thm_PositivityTheory_KCo_action_uniqueness
import Theorems.hex_ca.hex_e7.Thm_PositivityTheory_KCo_adjoint_statement
import Theorems.hex_bc.hex_3c.Thm_PositivityTheory_KCo_cyclicity
import Theorems.hex_c1.hex_d9.Thm_PositivityTheory_KCo_dictX_of
import Theorems.hex_ea.hex_01.Thm_PositivityTheory_KCo_model_existence
import Theorems.hex_37.hex_e7.Thm_PositivityTheory_KCo_section_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.KCo
namespace PositivityTheory.KCo
theorem _root_.solution : DictX := dictX_of model_existence cyclicity adjoint_statement section_statement action_uniqueness
end PositivityTheory.KCo
