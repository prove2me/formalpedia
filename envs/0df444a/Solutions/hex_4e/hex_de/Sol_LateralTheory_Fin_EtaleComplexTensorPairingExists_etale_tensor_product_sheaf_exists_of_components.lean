-- Prove2me | solution 1 for LateralTheory.Fin.EtaleComplexTensorPairingExists.etale_tensor_product_sheaf_exists_of_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:59:45.424717+00:00
-- url     : https://prove2.me/submissions/8ba33465-1217-4b1d-b764-e76fe773fb45

import Definitions.hex_44.hex_bf.Def_Development_EtaleCohomology_TateTwists_EtaleSheafTensorComplexExists
import Definitions.hex_c0.hex_d0.Def_Development_EtaleCohomology_TateTwists_EtaleTensorComplexExistsOfSheafTensorComplex
import Definitions.hex_fb.hex_b4.Def_Development_EtaleCohomology_TateTwists_EtaleTensorProductSheafExistsOfComponents
import Theorems.hex_b8.hex_38.Thm_LateralTheory_EtaleFoundations_etale_sheaf_tensor_complex_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleComplexTensorPairingExists
namespace LateralTheory.Fin.EtaleComplexTensorPairingExists
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleSheafTensorComplexExists := by
  apply LateralTheory.EtaleFoundations.etale_sheaf_tensor_complex_exists
end LateralTheory.Fin.EtaleComplexTensorPairingExists
