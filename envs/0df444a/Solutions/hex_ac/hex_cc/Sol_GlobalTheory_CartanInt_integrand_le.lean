-- Prove2me | solution 1 for GlobalTheory.CartanInt.integrand_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:55:23.126188+00:00
-- url     : https://prove2.me/submissions/25f0d5fd-f639-4d76-9b92-94f7081f88bc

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
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_db.hex_6a.Thm_GlobalTheory_CartanInt_cartanB_mul_eP
import Theorems.hex_09.hex_ac.Thm_GlobalTheory_CartanInt_one_le_polJ
import Theorems.hex_bf.hex_69.Thm_GlobalTheory_CartanInt_polJ_le_exp
import Theorems.hex_c4.hex_7f.Thm_GlobalTheory_T_sum_norm_entries_le_sum_singularValues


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
theorem _root_.solution {c : ℝ} (hc : 2 * (((p + q : ℕ) : ℝ) - 1) < c) {k : UpqT p q} (hk : k ∈ Kc p q)
    (B : Fin p → Fin q → ℂ) : coshPow c (k * eP B) * polJ (pY B) ≤ (2 : ℝ) ^ (c * (min p q : ℕ)) *
      Real.exp (-((c - 2 * (((p + q : ℕ) : ℝ) - 1)) / ((((p + q : ℕ) : ℝ) + 1) / 2) * ∑ i, ∑ j, ‖B i j‖)) := by
  have h1 : coshPow c (k * eP B) ≤ (2 : ℝ) ^ (c * (min p q : ℕ)) *
      Real.exp (-(c * ∑ i ∈ Finset.range (min p q), singVal (Matrix.of B) i)) := by
    unfold coshPow
    rw [cartanB_mul_eP hk, Real.rpow_mul_natCast (by norm_num), Finset.mul_sum, ← Finset.sum_neg_distrib,
      Real.exp_sum, ← Finset.card_range (min p q), ← Finset.prod_const, Finset.card_range,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun i _ => (Real.rpow_pos_of_pos (Real.cosh_pos _) _).le) fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have hc0 : 0 ≤ c := by
      have : (1 : ℝ) ≤ ((p + q : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p + q)
      linarith
    set s := singVal (Matrix.of B) i
    have b1 : Real.exp s / 2 ≤ Real.cosh s := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-s)]
    calc Real.cosh s ^ (-c) ≤ (Real.exp s / 2) ^ (-c) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) b1 (by linarith)
      _ = _ := by
          rw [Real.div_rpow (by positivity) (by norm_num), ← Real.exp_mul, Real.rpow_neg (by norm_num),
            div_inv_eq_mul, mul_comm]
          congr 2; ring
  have h2 := polJ_le_exp (Matrix.of B)
  have h3 := GlobalTheory.T.sum_norm_entries_le_sum_singularValues p q (Matrix.of B)
  refine (mul_le_mul h1 h2 (zero_le_one.trans (one_le_polJ _)) (by positivity)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have hs : 0 < (((p + q : ℕ) : ℝ) + 1) / 2 := by positivity
  have h4 : (c - 2 * (((p + q : ℕ) : ℝ) - 1)) / ((((p + q : ℕ) : ℝ) + 1) / 2) * ∑ i, ∑ j, ‖B i j‖ ≤
      (c - 2 * (((p + q : ℕ) : ℝ) - 1)) * ∑ i ∈ Finset.range (min p q), singVal (Matrix.of B) i := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [div_le_iff₀' hs]; exact h3
  linarith
end GlobalTheory.CartanInt
