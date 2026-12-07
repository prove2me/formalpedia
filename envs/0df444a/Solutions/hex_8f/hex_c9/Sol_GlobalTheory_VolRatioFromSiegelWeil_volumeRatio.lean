-- Prove2me | solution 1 for GlobalTheory.VolRatioFromSiegelWeil.volumeRatio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:54:15.550838+00:00
-- url     : https://prove2.me/submissions/a8bd8bbd-09cf-4ff1-9c7d-58c307efde9d

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_60.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolumeRatio
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_38.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelOneVectorMeasurableOfCompactSupportStatement
import Definitions.hex_de.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHyperplaneVolumeRatioSiegelWeil
import Theorems.hex_62.hex_89.Thm_GlobalTheory_GaussMean_oneVectorCc_of_siegelWeil
import Theorems.hex_58.hex_ac.Thm_GlobalTheory_T_siegel_one_vector_measurable_of_compactSupport
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_VolRatioFromSecondClause_volumeRatio


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.VolRatioFromSiegelWeil
namespace GlobalTheory.VolRatioFromSiegelWeil
theorem _root_.solution :
    HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → ∀ D : Formalism.BasicNotions.D7, Formalism.MainNotions.RT.MassRatioUnderVolume D :=
  fun hP =>
    GlobalTheory.VolRatioFromSecondClause.volumeRatio
      (GlobalTheory.T.siegel_one_vector_measurable_of_compactSupport (GlobalTheory.GaussMean.oneVectorCc_of_siegelWeil hP))
end GlobalTheory.VolRatioFromSiegelWeil
