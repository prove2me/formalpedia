-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KAway.awayAct_of_tAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:51:59.263348+00:00
-- url     : https://prove2.me/submissions/1bb58003-b157-4536-ba77-3581e0795004

import Definitions.hex_ff.hex_e3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_AwayActOf
import Definitions.hex_ad.hex_71.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_FinTop
import Definitions.hex_1a.hex_33.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_InFrameInvOf
import Definitions.hex_a3.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_WeylElementTransposeMul
import Definitions.hex_f9.hex_8e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_AwayActOfTAll
import Theorems.hex_81.hex_64.Thm_PositivityTheory_SiegelWeilFormula_KAway_adDecomp
import Theorems.hex_b3.hex_b0.Thm_PositivityTheory_SiegelWeilFormula_KAway_awayAct_of
import Theorems.hex_69.hex_d5.Thm_PositivityTheory_SiegelWeilFormula_kfour_auxEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KAway
namespace PositivityTheory.SiegelWeilFormula.KAway
theorem _root_.solution (hT : PositivityTheory.SiegelWeilFormula.TAll) : PositivityTheory.SiegelWeilFormula.AwayAct :=
  awayAct_of hT PositivityTheory.SiegelWeilFormula.kfour.auxEx adDecomp
end PositivityTheory.SiegelWeilFormula.KAway
