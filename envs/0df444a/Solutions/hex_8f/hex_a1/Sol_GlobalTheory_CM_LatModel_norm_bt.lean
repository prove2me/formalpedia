-- Prove2me | solution 1 for GlobalTheory.CM.LatModel.norm_bt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:25:36.501972+00:00
-- url     : https://prove2.me/submissions/7d2beb75-1065-4168-ae1c-d3e304e7cc68

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalRootReZeroImSq
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_EqZeroOfOppositeSign
import Definitions.hex_e3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TwoMulEqOfIsTypeFn
import Definitions.hex_60.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsEmptyCmLatZero
import Theorems.hex_98.hex_46.Thm_GlobalTheory_CM_LatModel_conj_bt
import Theorems.hex_ce.hex_5b.Thm_GlobalTheory_CM_CyclotomicTwentyEight_conj_bt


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
theorem _root_.solution : bt * IsCMField.ringOfIntegersComplexConj CyclotomicFieldTwentyEight bt * host.rt = (-z + z ^ 3 - z ^ 9) * dd := by
  rw [conj_bt]
  change _ * (2 * half - 1) = _
  unfold bt half dd
  linear_combination ((1) * z ^ 0 + (-3) * z ^ 2 + (3) * z ^ 4 + (-1) * z ^ 6 + (6) * z ^ 8 + (-5) * z ^ 10 + (3) * z ^ 12 + (3) * z ^ 14 + (-3) * z ^ 16 + (-2) * z ^ 18 + (2) * z ^ 22 + (2) * z ^ 24) * z_root
end GlobalTheory.CM.LatModel
