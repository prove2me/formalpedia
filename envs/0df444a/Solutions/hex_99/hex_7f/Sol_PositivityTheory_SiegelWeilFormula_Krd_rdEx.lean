-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Krd.rdEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:11:34.288543+00:00
-- url     : https://prove2.me/submissions/2c25e8bd-0c3a-4dff-90fd-07cf5573ccf2

import Definitions.hex_82.hex_a6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_FrameOfSig
import Definitions.hex_79.hex_25.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_RDIota
import Definitions.hex_e4.hex_1f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_RdEx
import Theorems.hex_58.hex_df.Thm_PositivityTheory_SiegelWeilFormula_Krd_epsEx
import Theorems.hex_08.hex_85.Thm_PositivityTheory_SiegelWeilFormula_Krd_frEx
import Theorems.hex_83.hex_e1.Thm_PositivityTheory_SiegelWeilFormula_Krd_iotaEx
import Theorems.hex_db.hex_21.Thm_PositivityTheory_SiegelWeilFormula_Krd_rdEx_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Krd
namespace PositivityTheory.SiegelWeilFormula.Krd
theorem _root_.solution : RDEx := rdEx_of epsEx frEx iotaEx
end PositivityTheory.SiegelWeilFormula.Krd
