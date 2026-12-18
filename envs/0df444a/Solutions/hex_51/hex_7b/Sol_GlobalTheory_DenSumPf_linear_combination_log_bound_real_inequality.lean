-- Prove2me | solution 1 for GlobalTheory.DenSumPf.linear_combination_log_bound_real_inequality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T22:33:32.647701+00:00
-- url     : https://prove2.me/submissions/e804eab9-e2e2-4a45-9858-08b3031d1f3b

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_c5.hex_2a.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FunDen
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassC0PrimeNotExceptional
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_e2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearCombinationLogBoundRealInequality
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Finset
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (betaBound_vp cE_vp n_vp c_vp a0 delta_vp IsClassZetaVals)
open GlobalTheory GlobalTheory.DenSumPf
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
namespace GlobalTheory.DenSumPf
theorem _root_.solution (K k2 c t lg Λ : ℝ) (hK : 0 ≤ K) (hk : 0 ≤ k2) (ht0 : 0 ≤ t) (ht : t ≤ 3 / 2) (hlg : 0 ≤ lg)
    (hc : c * lg ≤ Λ) (hlΛ : lg ≤ Λ) : (K * c + k2 * (2 * c + 1 + t)) * lg ≤ (K + 5 * k2) * Λ := by
  have hΛ : 0 ≤ Λ := hlg.trans hlΛ
  have h3 : t * lg ≤ 3 / 2 * Λ := mul_le_mul ht hlΛ hlg (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hc hK, mul_le_mul_of_nonneg_left hc hk, mul_le_mul_of_nonneg_left hlΛ hk,
    mul_le_mul_of_nonneg_left h3 hk, mul_nonneg hk hΛ]
end GlobalTheory.DenSumPf
