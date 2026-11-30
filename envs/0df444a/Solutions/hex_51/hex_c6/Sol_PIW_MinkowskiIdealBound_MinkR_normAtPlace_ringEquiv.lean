-- Prove2me | solution 1 for PIW.MinkowskiIdealBound.MinkR.normAtPlace_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:37:10.927057+00:00
-- url     : https://prove2.me/submissions/b0acec22-ba24-4cda-bd6a-d351bd04e7bb

import Mathlib
import Definitions.hex_7e.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_VecNormNonneg
import Definitions.hex_d5.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_MinkReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory Module
open scoped Pointwise
noncomputable section
open PIW PIW.MinkowskiIdealBound PIW.MinkowskiIdealBound.MinkR
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
namespace PIW.MinkowskiIdealBound.MinkR
theorem _root_.solution (y : InfiniteAdeleRing F) (w : InfinitePlace F) :
    normAtPlace w (InfiniteAdeleRing.ringEquiv_mixedSpace F y) = ‖y w‖ := by
  by_cases hw : w.IsReal
  · rw [normAtPlace_apply_of_isReal hw, InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero
      (map_zero _) _
  · have hc : w.IsComplex := not_isReal_iff_isComplex.mp hw
    rw [normAtPlace_apply_of_isComplex hc, InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    exact (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
      (map_zero _) _
end PIW.MinkowskiIdealBound.MinkR
