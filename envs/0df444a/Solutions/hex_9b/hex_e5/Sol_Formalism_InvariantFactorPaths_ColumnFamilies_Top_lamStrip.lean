-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.ColumnFamilies.Top.lamStrip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T11:32:39.364903+00:00
-- url     : https://prove2.me/submissions/746102d0-9cbb-4487-bbd0-502104853a16

import Definitions.hex_d7.hex_a4.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_StripDataTensorColumnFamilies
import Definitions.hex_ea.hex_e7.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_CntSym
import Definitions.hex_96.hex_52.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_CntLam
import Definitions.hex_5f.hex_da.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_SymStrip
import Definitions.hex_db.hex_08.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_SymDStrip
import Definitions.hex_73.hex_fe.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_LamStrip
import Definitions.hex_12.hex_a2.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_ClosureSecondPart
import Theorems.hex_4d.hex_67.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_exterior_power_count_holds
import Theorems.hex_87.hex_c4.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_lamStrip_of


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
theorem _root_.solution : LamStrip := lamStrip_of exterior_power_count_holds
end Formalism.InvariantFactorPaths.ColumnFamilies.Top
