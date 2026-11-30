-- Prove2me | solution 1 for LateralTheory.Fin.FinDense.etale_divisibility_chain_of_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:01:08.239876+00:00
-- url     : https://prove2.me/submissions/4cfc0d06-e5d6-4c25-8211-37e6dd499198

import Definitions.hex_a5.hex_8d.Def_Development_EtaleCohomology_DivisorCycles_SepPolyProof
import Definitions.hex_07.hex_50.Def_Development_EtaleCohomology_DivisorCycles_ChainPf
import Definitions.hex_70.hex_dd.Def_Development_EtaleCohomology_DivisorCycles_OpenCosetPf
import Definitions.hex_67.hex_e4.Def_Development_EtaleCohomology_DivisorCycles_FinDensePf
import Definitions.hex_cf.hex_39.Def_Development_EtaleCohomology_DivisorCycles_FinFinDense
import Theorems.hex_b1.hex_f5.Thm_LateralTheory_DivDb_Chain_of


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
theorem _root_.solution : LateralTheory.DivDb.Chain := by
  apply LateralTheory.DivDb.Chain_of
end LateralTheory.Fin.FinDense
