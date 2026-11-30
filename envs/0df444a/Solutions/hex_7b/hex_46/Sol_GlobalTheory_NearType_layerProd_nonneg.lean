-- Prove2me | solution 1 for GlobalTheory.NearType.layerProd_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:58:24.290511+00:00
-- url     : https://prove2.me/submissions/1132f6eb-27b3-4372-b1f4-b87f593423fa

import Mathlib
import Definitions.hex_2e.hex_c4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_CuspFrame
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_d0.hex_f0.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_PointwiseKernelBound
import Definitions.hex_eb.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_NearNonzeroTerms
import Definitions.hex_f4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LayerProdCountMulDensityLeTwo
import Definitions.hex_1d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PowLePowRatio
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Definitions.hex_05.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSizeEqLeast
import Definitions.hex_59.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SizeIntegralsAndCardCompositions
import Definitions.hex_18.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRadicalSpanPrimeOfNcardPrimesOverEqFinrank
import Definitions.hex_dd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountHypPAtAddQAt
import Definitions.hex_84.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralTypeLe
import Definitions.hex_4c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTermsModeratePointsOneTypeBound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.NearType
open GlobalTheory.FlagMeas
namespace GlobalTheory.NearType
theorem _root_.solution (n f : ℕ) {a : ℕ} (j : Fin a → ℕ) (de : ℝ) (hde : 0 ≤ de) (τ : Fin a → ℝ)
    (hτ : ∀ i, 0 < τ i) : 0 ≤ layerProd n f j τ (fun la => 1 + 12 * de / la) := by
  have hG : ∀ la : ℝ, 0 < la → 0 ≤ 1 + 12 * de / la := fun la hla =>
    add_nonneg zero_le_one (div_nonneg (mul_nonneg (by norm_num) hde) hla.le)
  unfold layerProd
  apply mul_nonneg
  · refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun k _ => ?_
    exact mul_nonneg (pow_nonneg (hG _ (div_pos (hτ i) (hτ k))) _)
      (pow_nonneg (hG _ (mul_pos (hτ i) (hτ k))) _)
  · refine Finset.prod_nonneg fun i _ => ?_
    exact mul_nonneg (pow_nonneg (hG _ (hτ i)) _) (pow_nonneg (hG _ (pow_pos (hτ i) 2)) _)
end GlobalTheory.NearType
