-- Prove2me | solution 1 for PositivityTheory.PfSWUS.SwFockk.heightWN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:07:16.818028+00:00
-- url     : https://prove2.me/submissions/8d043b6c-dc5f-44fd-a248-ed9a4abb8347

import Definitions.hex_77.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_FockLatticeHeights_HeightWNOfFin
import Definitions.hex_bc.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_BlockMulVec_BotVBlk4MulVec
import Definitions.hex_a1.hex_3c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_FockLatticeHeights_HWFinal
import Theorems.hex_f7.hex_b2.Thm_PositivityTheory_PfSWUS_SwFockk_heightWN_of_fin
import Theorems.hex_86.hex_19.Thm_PositivityTheory_PfSWUS_SwsHwfin_hwFin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.PfSWUS PositivityTheory.PfSWUS.SwFockk
namespace PositivityTheory.PfSWUS.SwFockk
theorem _root_.solution : PositivityTheory.PfSWUS.SwMatch.HeightWN :=
  heightWN_of_fin PositivityTheory.PfSWUS.SwsHwfin.hwFin
end PositivityTheory.PfSWUS.SwFockk
