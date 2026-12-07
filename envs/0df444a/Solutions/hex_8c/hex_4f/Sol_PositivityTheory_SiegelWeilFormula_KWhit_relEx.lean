-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KWhit.relEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:32:46.350744+00:00
-- url     : https://prove2.me/submissions/29d0beb7-4660-45d2-83a4-f5ec0d67d941

import Definitions.hex_49.hex_fc.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_ExistsRationalMatrixUnipotent
import Definitions.hex_bf.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_SdEx
import Definitions.hex_64.hex_9f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaPlaces_Assemble
import Definitions.hex_fb.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_RelExOf
import Theorems.hex_5b.hex_5e.Thm_PositivityTheory_SiegelWeilFormula_KWhit_relEx_of
import Theorems.hex_48.hex_c7.Thm_PositivityTheory_SiegelWeilFormula_KWhit_relAlg_pf
import Theorems.hex_2d.hex_6e.Thm_PositivityTheory_SiegelWeilFormula_KWhit_sdEx
import Theorems.hex_f8.hex_11.Thm_PositivityTheory_SiegelWeilFormula_ThetaDictR_relReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
open PositivityTheory.SiegelWeilFormula
namespace PositivityTheory.SiegelWeilFormula.KWhit
theorem _root_.solution : RelEx := relEx_of relAlg_pf sdEx ThetaDictR.relReal
end PositivityTheory.SiegelWeilFormula.KWhit
