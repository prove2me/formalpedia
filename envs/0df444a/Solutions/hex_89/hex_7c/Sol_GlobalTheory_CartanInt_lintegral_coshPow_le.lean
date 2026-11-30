-- Prove2me | solution 1 for GlobalTheory.CartanInt.lintegral_coshPow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:05:18.245701+00:00
-- url     : https://prove2.me/submissions/90e9e4ed-31cb-4ff6-8993-58e44fe3284c

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_cb.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsInvInvariantOfRight
import Definitions.hex_8c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumNormEntriesLeSumSingularValuesStatement
import Definitions.hex_1b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableCoshPowStatement
import Definitions.hex_1a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralExpNegMulSumNormStatement
import Definitions.hex_75.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LamBallULeStatement
import Definitions.hex_a5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpLogNearOneStatement
import Definitions.hex_66.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHermitianLogUnitaryBlockDiagonalStatement
import Definitions.hex_5d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumNormSqExpHermSubOneLeBlockMatStatement
import Definitions.hex_9b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsometricChartBlockHermitianStatement
import Definitions.hex_68.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InvariantMeasureLowerBoundOfChartStatement
import Definitions.hex_2d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoshConstNumericalBoundStatement
import Definitions.hex_23.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MatrixEntryNormSumUpperRightBlockElementPLe
import Theorems.hex_ac.hex_cc.Thm_GlobalTheory_CartanInt_integrand_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_af.hex_cb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CartanCoshPower_coshPow_pos
import Theorems.hex_41.hex_02.Thm_GlobalTheory_T_lintegral_exp_neg_mul_sum_norm_matrix
import Theorems.hex_05.hex_c4.Thm_P2M_GlobalTheory_T_measurable_coshPow__2ba3db3990fd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CartanInt
variable {p q : ℕ}
namespace GlobalTheory.CartanInt
theorem _root_.solution (m mK : Measure (UpqT p q)) (C : ℝ) (hC : 0 < C)
    (hprob : IsProbabilityMeasure mK) (hK0 : mK (Kc p q)ᶜ = 0)
    (hf : ∀ f : UpqT p q → ENNReal, Measurable f → ∫⁻ g, f g ∂m = ENNReal.ofReal C *
      ∫⁻ B : Fin p → Fin q → ℂ, (∫⁻ k, f (k * eP B) ∂mK) * ENNReal.ofReal (polJ (pY B)))
    {c : ℝ} (hc : 2 * (((p + q : ℕ) : ℝ) - 1) < c) :
    ∫⁻ g, ENNReal.ofReal (coshPow c g) ∂m ≤ ENNReal.ofReal (C * ((2 : ℝ) ^ (c * (min p q : ℕ)) *
      (2 * Real.pi / ((c - 2 * (((p + q : ℕ) : ℝ) - 1)) / ((((p + q : ℕ) : ℝ) + 1) / 2)) ^ 2) ^ (p * q))) := by
  rw [hf _ (GlobalTheory.T.measurable_coshPow' p q c).ennreal_ofReal, ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul (by positivity),
    ← GlobalTheory.T.lintegral_exp_neg_mul_sum_norm_matrix p q _ (div_pos (by linarith) (by positivity)), ← lintegral_const_mul' (ENNReal.ofReal (2 ^ _)) _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right (lintegral_mono fun B => ?_) _
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (by positivity)]
  refine le_trans (lintegral_mono_ae ?_) (le_of_eq (by rw [lintegral_const, measure_univ, mul_one]))
  filter_upwards [show ∀ᵐ k ∂mK, k ∈ Kc p q from hK0] with k hk
  rw [← ENNReal.ofReal_mul (coshPow_pos _ _).le]
  exact ENNReal.ofReal_le_ofReal (integrand_le hc hk B)
end GlobalTheory.CartanInt
