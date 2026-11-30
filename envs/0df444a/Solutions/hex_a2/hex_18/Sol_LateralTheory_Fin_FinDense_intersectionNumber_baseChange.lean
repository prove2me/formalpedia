-- Prove2me | solution 1 for LateralTheory.Fin.FinDense.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:11:31.433791+00:00
-- url     : https://prove2.me/submissions/92476f44-a1a2-45ee-9081-eab2e084d79e

import Definitions.hex_a5.hex_8d.Def_Development_EtaleCohomology_DivisorCycles_SepPolyProof
import Definitions.hex_07.hex_50.Def_Development_EtaleCohomology_DivisorCycles_ChainPf
import Definitions.hex_70.hex_dd.Def_Development_EtaleCohomology_DivisorCycles_OpenCosetPf
import Definitions.hex_67.hex_e4.Def_Development_EtaleCohomology_DivisorCycles_FinDensePf
import Definitions.hex_cf.hex_39.Def_Development_EtaleCohomology_DivisorCycles_FinFinDense
import Theorems.hex_78.hex_7d.Thm_LateralTheory_Fin_FinDense_etale_finite_image_dense_holds_assembled

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.FinDense
namespace LateralTheory.Fin.FinDense
theorem _root_.solution : LateralTheory.DivDb.FinDense := etale_finite_image_dense_holds_assembled
end LateralTheory.Fin.FinDense
