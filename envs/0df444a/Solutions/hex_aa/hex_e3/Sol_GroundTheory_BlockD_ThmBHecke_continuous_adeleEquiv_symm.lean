-- Prove2me | solution 1 for GroundTheory.BlockD.ThmBHecke.continuous_adeleEquiv_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:33:10.301709+00:00
-- url     : https://prove2.me/submissions/89bf3f3f-081e-41ac-8644-45c9c4c4ab4c

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_bb.hex_41.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteTensor
import Definitions.hex_ab.hex_79.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeTensor
import Theorems.hex_43.hex_22.Thm_GroundTheory_Global_AdeleBaseChange_isModuleTopology_adeleRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped TensorProduct NumberField.AdeleRing
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GroundTheory.Global GroundTheory.Global.AdeleBaseChange
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.ThmBHecke
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GroundTheory.BlockD.ThmBHecke
theorem _root_.solution : Continuous (adeleEquiv F E).symm := by
  have := isModuleTopology_adeleRing (K := F) (L := E)
  have := IsModuleTopology.toContinuousAdd (AF F) (AE F E)
  exact IsModuleTopology.continuous_of_linearMap (adeleEquiv F E).symm.toLinearMap
end GroundTheory.BlockD.ThmBHecke
