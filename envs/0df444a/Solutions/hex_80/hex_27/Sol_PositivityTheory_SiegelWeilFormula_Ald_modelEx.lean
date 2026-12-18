-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ald.modelEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:04:35.078656+00:00
-- url     : https://prove2.me/submissions/34a6941d-059a-4a92-ab1f-f3223dc0c4a1

import Definitions.hex_06.hex_39.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ModelExistenceOfSiegel
import Definitions.hex_ce.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SiegelP
import Definitions.hex_4b.hex_9d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ModelEx
import Theorems.hex_23.hex_05.Thm_PositivityTheory_SiegelWeilFormula_Ald_model_existence_of_siegel
import Theorems.hex_33.hex_17.Thm_PositivityTheory_SiegelWeilFormula_Ald_siegelSmall_of_slice
import Theorems.hex_45.hex_7f.Thm_PositivityTheory_SiegelWeilFormula_Ald_sliceFacts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
namespace PositivityTheory.SiegelWeilFormula.Ald
theorem _root_.solution : ModelEx := model_existence_of_siegel (siegelSmall_of_slice sliceFacts)
end PositivityTheory.SiegelWeilFormula.Ald
