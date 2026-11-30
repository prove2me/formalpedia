-- Prove2me | solution 1 for Formalism.MainNotions.SchurRelationsDiscreteSeries.num_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:19:46.683567+00:00
-- url     : https://prove2.me/submissions/e6bc6b7a-ae82-4b0d-b6ff-f11b7bb16ce2

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_2a.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker
import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_e8.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SchurRelationsDiscreteSeries
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SchurRelationsDiscreteSeries
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.BridgeLemma ValuativeRel IsDedekindDomain NumberField Ideal
namespace Formalism.MainNotions.SchurRelationsDiscreteSeries
theorem _root_.solution (k m f : ℕ) (hm : 2 ≤ m) (h1 : m ^ 4 ≤ f) (h2 : f ≤ k) : 32 * f ≤ 2 ^ (k - m) := by
  have h8 : 8 * m ≤ m ^ 4 := by
    have : 8 ≤ m ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ m ^ 3 := Nat.pow_le_pow_left hm 3
    calc 8 * m ≤ m ^ 3 * m := Nat.mul_le_mul_right m this
      _ = m ^ 4 := by ring
  have h16 : 16 ≤ m ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ m ^ 4 := Nat.pow_le_pow_left hm 4
  have hk : k < 4 * 2 ^ (k / 4) := by
    have := Nat.lt_two_pow_self (n := k / 4)
    omega
  have he : k / 4 + 7 ≤ k - m := by omega
  calc 32 * f ≤ 32 * k := by omega
    _ ≤ 32 * (4 * 2 ^ (k / 4)) := by omega
    _ = 2 ^ (k / 4 + 7) := by rw [pow_add]; ring
    _ ≤ 2 ^ (k - m) := Nat.pow_le_pow_right (by norm_num) he
end Formalism.MainNotions.SchurRelationsDiscreteSeries
