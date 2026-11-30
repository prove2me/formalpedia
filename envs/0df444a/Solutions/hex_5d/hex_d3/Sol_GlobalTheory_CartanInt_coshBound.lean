-- Prove2me | solution 1 for GlobalTheory.CartanInt.coshBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:02:16.504119+00:00
-- url     : https://prove2.me/submissions/f035d53f-ad64-48d0-a7fc-3d11d2d3484e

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
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_CartanInt_const_le
import Theorems.hex_89.hex_7c.Thm_GlobalTheory_CartanInt_lintegral_coshPow_le
import Theorems.hex_27.hex_33.Thm_GlobalTheory_CartanInt_coshPow_anti
import Theorems.hex_b9.hex_7f.Thm_GlobalTheory_CartanInt_coshFinite
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_51.hex_96.Thm_GlobalTheory_CartanInt_haar_polar
import Theorems.hex_af.hex_cb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CartanCoshPower_coshPow_pos
import Theorems.hex_51.hex_80.Thm_GlobalTheory_T_cosh_constant_le_exp_three_mul_sq_mul_log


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
theorem _root_.solution : CoshBound := by
  intro p q m hm n t hn
  have hn' : ((p + q : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : p + q ≤ n)
  have hi := coshFinite p q m hm (2 * n) (by linarith)
  have hc : 2 * (((p + q : ℕ) : ℝ) - 1) < 2 * ((p + q : ℕ) : ℝ) := by linarith
  have hi' := coshFinite p q m hm _ hc
  refine ⟨hi, (integral_mono hi hi' fun g => coshPow_anti (by linarith) g).trans ?_⟩
  obtain ⟨C, mK, hC, hprob, hK0, hleft, hf⟩ := haar_polar p q m hm.1
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun g => (coshPow_pos _ g).le) hi'.1]
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
    ((lintegral_coshPow_le m mK C hC hprob hK0 hf hc).trans (ENNReal.ofReal_le_ofReal ?_))
  refine le_trans ?_ (GlobalTheory.T.cosh_constant_le_exp_three_mul_sq_mul_log p q)
  rw [show 2 * ((p + q : ℕ) : ℝ) - 2 * (((p + q : ℕ) : ℝ) - 1) = 2 by ring,
    show 2 * ((p + q : ℕ) : ℝ) * ((min p q : ℕ) : ℝ) = ((2 * (p + q) * min p q : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right (const_le m mK hm C hC hprob hK0 hleft hf) (by positivity)
end GlobalTheory.CartanInt
