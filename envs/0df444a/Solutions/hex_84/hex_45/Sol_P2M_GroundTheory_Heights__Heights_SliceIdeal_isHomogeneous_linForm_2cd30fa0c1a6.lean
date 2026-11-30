-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceIdeal_isHomogeneous_linForm_2cd30fa0c1a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:21:47.083332+00:00
-- url     : https://prove2.me/submissions/b81d2035-024a-4f8f-a68b-939583458805

import Mathlib
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_7b.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_MeasurableOfContinuousOnNeZero
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Theorems.hex_cb.hex_66.Thm_GroundTheory_Arith_Toric_LowerBound_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
open scoped nonZeroDivisors
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace SliceIdeal
theorem _root_.solution {n : ℕ} (u : Fin n → ℂ) : (linForm u).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (u j) j
end SliceIdeal
end GroundTheory.Heights₂.Heights
