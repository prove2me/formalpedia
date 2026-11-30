-- Prove2me | solution 1 for GlobalTheory.T.normDecompositionCond_famP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:18:01.281653+00:00
-- url     : https://prove2.me/submissions/5dcbe340-51c8-4125-9d4f-ed47cb447243

import Mathlib
import Definitions.hex_d3.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePrimeValuationSumEqLogGapFamily
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_ad.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePrimeValuationSumEqLogGapFamilyStatement
import Theorems.hex_47.hex_39.Thm_GlobalTheory_TypeValNN_typePrime_valuationSum_eq_logGap_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {eps : ℝ} (Fm : FamP eps) (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.WeightDegreeSizes.NormDecompositionCond (Fm.D x i) (Fm.ex x hx i).errX := by
  first | exact @GlobalTheory.TypeValNN.typePrime_valuationSum_eq_logGap_family | exact GlobalTheory.TypeValNN.typePrime_valuationSum_eq_logGap_family | (intros; apply GlobalTheory.TypeValNN.typePrime_valuationSum_eq_logGap_family <;> assumption)
end _root_.GlobalTheory.T
