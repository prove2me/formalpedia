-- Prove2me | solution 1 for GroundTheory.Global.completionConj_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:59:41.476546+00:00
-- url     : https://prove2.me/submissions/041ed43e-cb10-4719-82fc-c024611d7d55

import Mathlib
import Definitions.hex_5c.hex_42.Def_GroundTheory_GlobalFields_InfiniteNormIndex_LocalSymbol
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_d3.hex_ac.Def_GroundTheory_GlobalFields_NormResidueSymbol_Infinite
import Theorems.hex_0a.hex_33.Thm_GroundTheory_Global_conjAt_of_isReal
import Theorems.hex_1b.hex_92.Thm_GroundTheory_Global_isConj_conjAt
import Theorems.hex_67.hex_a7.Thm_GroundTheory_Global_extensionEmbedding_algebraMap_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.ComplexEmbedding
open scoped NumberField.LiesOver ComplexConjugate
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L] {v : InfinitePlace K}
  (w : InfinitePlace L) [w.LiesOver v]
namespace GroundTheory.Global
theorem _root_.solution (hv : v.IsReal) (l : L) :
    InfinitePlace.completionConj (w := w) hv (algebraMap L w.Completion l) =
      algebraMap L w.Completion (conjAt K w l) := by
  by_cases hw : w.IsComplex
  · have hram : w.IsRamified K :=
      isRamified_iff.2 ⟨hw, by rw [InfinitePlace.LiesOver.comap_eq w v]; exact hv⟩
    apply (extensionEmbedding w).injective
    rw [InfinitePlace.extensionEmbedding_completionConj, extensionEmbedding_algebraMap_self,
      extensionEmbedding_algebraMap_self, (isConj_conjAt hram).eq, starRingEnd_apply]
  · have hw' : w.IsReal := not_isComplex_iff_isReal.1 hw
    rw [InfinitePlace.completionConj, dif_neg hw, conjAt_of_isReal hw']
    rfl
end GroundTheory.Global
