-- Prove2me | solution 1 for GlobalTheory.Mass.massRatio_all_unramified_cmFields
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:48:10.235152+00:00
-- url     : https://prove2.me/submissions/fa4811ea-1210-4a8f-a353-a7e629d27b54

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelMassRatioUnimodularDefinite
import Definitions.hex_14.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MassRatioAllUnramifiedCmFields
import Theorems.hex_74.hex_f8.Thm_Formalism_MainNotions_StandardLattice_standardMassRatio_of_modelMassRatio
import Theorems.hex_59.hex_00.Thm_GlobalTheory_Mass_siegelMassRatio_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions
open GlobalTheory GlobalTheory.Mass
namespace GlobalTheory.Mass
theorem _root_.solution : StandardLattice.SiegelMassRatioCM :=
  Formalism.MainNotions.StandardLattice.standardMassRatio_of_modelMassRatio GlobalTheory.Mass.siegelMassRatio_holds
end GlobalTheory.Mass
