-- Prove2me | solution 1 for GlobalTheory.GaussMean.volumeStep_of_siegelWeil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:28:11.546108+00:00
-- url     : https://prove2.me/submissions/692a9ab6-e01b-44bb-8f24-44069ad251f6

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EnnrealVolumeRatioStepCancel
import Definitions.hex_55.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoTsumOfMonotone
import Definitions.hex_1a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelMeanCcOfOneVectorCc
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_75.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeStepOfSiegelWeil
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_GaussMean_Limit_siegelMean_of_cc
import Theorems.hex_24.hex_55.Thm_GlobalTheory_GaussMean_Step_volumeStep_of_siegelMean
import Theorems.hex_62.hex_89.Thm_GlobalTheory_GaussMean_oneVectorCc_of_siegelWeil
import Theorems.hex_17.hex_63.Thm_GlobalTheory_OneVectorMean_siegelMeanCc_of_oneVectorCc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FlagMeas GlobalTheory.GaussMean
open GlobalTheory GlobalTheory.GaussMean
namespace GlobalTheory.GaussMean
theorem _root_.solution :
    HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → VolumeStep := fun h =>
  GlobalTheory.GaussMean.Step.volumeStep_of_siegelMean
    (GlobalTheory.GaussMean.Limit.siegelMean_of_cc
      (GlobalTheory.OneVectorMean.siegelMeanCc_of_oneVectorCc
        (GlobalTheory.GaussMean.oneVectorCc_of_siegelWeil h)))
end GlobalTheory.GaussMean
