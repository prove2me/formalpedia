-- Prove2me | solution 1 for GlobalTheory.CM.LatModel.conj_bt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:11:41.544739+00:00
-- url     : https://prove2.me/submissions/fce1ab15-fb9e-431e-9946-70b1c806a683

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalRootReZeroImSq
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_EqZeroOfOppositeSign
import Definitions.hex_e3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TwoMulEqOfIsTypeFn
import Definitions.hex_60.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsEmptyCmLatZero
import Theorems.hex_8b.hex_8e.Thm_GlobalTheory_CM_LatModel_conj_cyclotomicTwentyEight_eq_neg_pow_thirteen
import Theorems.hex_86.hex_1f.Thm_GlobalTheory_CM_CyclotomicTwentyEight_conj_cyclotomicTwentyEight_eq_neg_pow_thirteen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Polynomial
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LatModel
namespace GlobalTheory.CM.LatModel
theorem _root_.solution : IsCMField.ringOfIntegersComplexConj CyclotomicFieldTwentyEight bt = (1 - z ^ 7) * (1 + z ^ 10) := by
  have h28 : z ^ 28 = 1 := z_prim.pow_eq_one
  have e1 : (-z ^ 13) ^ 7 = -z ^ 7 := by linear_combination -(z ^ 63 + z ^ 35 + z ^ 7) * h28
  have e2 : (-z ^ 13) ^ 4 = -z ^ 10 := by linear_combination z ^ 24 * h28 + z ^ 10 * z_pow_14
  rw [bt, map_mul, map_add, map_sub, map_one, map_pow, map_pow, conj_cyclotomicTwentyEight_eq_neg_pow_thirteen, e1, e2]
  ring
end GlobalTheory.CM.LatModel
