-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.locOpEx_of_tAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:21:10.709965+00:00
-- url     : https://prove2.me/submissions/1508128f-c25d-4160-9e3b-a84bf76bcfc0

import Definitions.hex_ed.hex_44.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_Assemble
import Definitions.hex_a3.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_WeylElementTransposeMul
import Definitions.hex_0a.hex_d7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_LocOpExOfTAll
import Theorems.hex_69.hex_d5.Thm_PositivityTheory_SiegelWeilFormula_kfour_auxEx
import Theorems.hex_ca.hex_63.Thm_PositivityTheory_SiegelWeilFormula_locOpEx_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.SiegelWeilFormula
namespace PositivityTheory.SiegelWeilFormula
theorem _root_.solution (hT : TAll) : LocOpEx := locOpEx_of hT kfour.auxEx
end PositivityTheory.SiegelWeilFormula
