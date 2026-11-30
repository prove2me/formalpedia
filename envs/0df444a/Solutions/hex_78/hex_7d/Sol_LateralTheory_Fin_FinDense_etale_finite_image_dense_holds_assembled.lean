-- Prove2me | solution 1 for LateralTheory.Fin.FinDense.etale_finite_image_dense_holds_assembled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:07:40.506301+00:00
-- url     : https://prove2.me/submissions/5c08040f-bfd5-42b8-be9d-4d2636ee6261

import Definitions.hex_a5.hex_8d.Def_Development_EtaleCohomology_DivisorCycles_SepPolyProof
import Definitions.hex_07.hex_50.Def_Development_EtaleCohomology_DivisorCycles_ChainPf
import Definitions.hex_70.hex_dd.Def_Development_EtaleCohomology_DivisorCycles_OpenCosetPf
import Definitions.hex_67.hex_e4.Def_Development_EtaleCohomology_DivisorCycles_FinDensePf
import Definitions.hex_cf.hex_39.Def_Development_EtaleCohomology_DivisorCycles_FinFinDense
import Theorems.hex_30.hex_34.Thm_LateralTheory_Fin_FinDense_etale_frobenius_charpoly_separable
import Theorems.hex_e3.hex_a6.Thm_LateralTheory_Fin_FinDense_etale_open_coset_condition_holds_assembled
import Theorems.hex_10.hex_1a.Thm_LateralTheory_DivDb_FinDense_of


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
theorem _root_.solution : LateralTheory.DivDb.FinDense := by
  apply LateralTheory.DivDb.FinDense_of <;> first | exact etale_frobenius_charpoly_separable | exact etale_open_coset_condition_holds_assembled
end LateralTheory.Fin.FinDense
