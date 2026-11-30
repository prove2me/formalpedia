-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.ColumnFamilies.Top.symDStrip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T11:32:41.897534+00:00
-- url     : https://prove2.me/submissions/ad713599-7a69-423b-85c7-3c24c195ac0a

import Definitions.hex_d7.hex_a4.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_StripDataTensorColumnFamilies
import Definitions.hex_ea.hex_e7.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_CntSym
import Definitions.hex_96.hex_52.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_CntLam
import Definitions.hex_5f.hex_da.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_SymStrip
import Definitions.hex_db.hex_08.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_SymDStrip
import Definitions.hex_73.hex_fe.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_LamStrip
import Definitions.hex_12.hex_a2.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_ClosureSecondPart
import Theorems.hex_8c.hex_f4.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_dual_symmetric_power_count_holds
import Theorems.hex_00.hex_6f.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_symDStrip_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.ColumnFamilies Formalism.InvariantFactorPaths.ColumnFamilies.Top
namespace Formalism.InvariantFactorPaths.ColumnFamilies.Top
theorem _root_.solution : SymDStrip := symDStrip_of dual_symmetric_power_count_holds
end Formalism.InvariantFactorPaths.ColumnFamilies.Top
