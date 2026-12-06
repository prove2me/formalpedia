-- Prove2me | solution 1 for CrystallineSemistableComparison.B.firstChern_compatible_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:40:16.215563+00:00
-- url     : https://prove2.me/submissions/c1a8b4be-5a66-4891-aa99-2435e7313f89

import Mathlib
import Definitions.hex_8f.hex_7e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_InWmTeichmullerSubOne
import Definitions.hex_b6.hex_d2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubsingletonH
import Definitions.hex_1b.hex_ab.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_PropsC
import Definitions.hex_7c.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FirstChernCompatibleL
import Theorems.hex_5f.hex_98.Thm_CrystallineSemistableComparison_B_P_firstChern_compatible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.B
variable (l : ℕ) [Fact l.Prime]
namespace CrystallineSemistableComparison.B
theorem _root_.solution : FirstChernCompatible l := P.firstChern_compatible l
end CrystallineSemistableComparison.B
