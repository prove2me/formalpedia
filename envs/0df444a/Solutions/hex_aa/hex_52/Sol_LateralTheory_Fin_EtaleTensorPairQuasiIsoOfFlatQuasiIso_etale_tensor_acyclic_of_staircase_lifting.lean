-- Prove2me | solution 1 for LateralTheory.Fin.EtaleTensorPairQuasiIsoOfFlatQuasiIso.etale_tensor_acyclic_of_staircase_lifting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:09:29.508766+00:00
-- url     : https://prove2.me/submissions/1f9e1404-327e-4a82-b986-077661a547d7

import Definitions.hex_34.hex_c7.Def_Development_EtaleCohomology_TateTwists_acycIffPf
import Definitions.hex_1d.hex_6f.Def_Development_EtaleCohomology_TateTwists_ColumnOf
import Definitions.hex_7d.hex_65.Def_Development_EtaleCohomology_TateTwists_StepPf
import Definitions.hex_3a.hex_a4.Def_Development_EtaleCohomology_TateTwists_TensorVanishing
import Definitions.hex_20.hex_55.Def_Development_EtaleCohomology_TateTwists_acycPf
import Definitions.hex_95.hex_1a.Def_Development_EtaleCohomology_TateTwists_conePf
import Definitions.hex_20.hex_e3.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPreservesQuasiIsoOfAcyclicAndCone
import Definitions.hex_78.hex_e9.Def_Development_EtaleCohomology_TateTwists_EtaleComplexAcyclicIffLocalExactness
import Theorems.hex_88.hex_3d.Thm_LateralTheory_Fin_EtaleTensorPairQuasiIsoOfFlatQuasiIso_etale_tensor_staircase_lifting_inductive
import Theorems.hex_1d.hex_8f.Thm_LateralTheory_EtaleFoundations_acyc_stair_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleTensorPairQuasiIsoOfFlatQuasiIso
namespace LateralTheory.Fin.EtaleTensorPairQuasiIsoOfFlatQuasiIso
theorem _root_.solution : LateralTheory.EtaleFoundations.acyc.stair := by
  apply LateralTheory.EtaleFoundations.acyc.stair_of <;> first | exact etale_tensor_staircase_lifting_inductive
end LateralTheory.Fin.EtaleTensorPairQuasiIsoOfFlatQuasiIso
