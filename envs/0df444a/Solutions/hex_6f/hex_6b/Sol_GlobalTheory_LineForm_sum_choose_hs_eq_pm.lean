-- Prove2me | solution 1 for GlobalTheory.LineForm.sum_choose_hs_eq_pm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:50.36737+00:00
-- url     : https://prove2.me/submissions/b2260ea5-7f7d-4d60-bd8b-caa8c4a56a3c

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AevalFibPowExplicit
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_8c.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingBinomialSumEqPolynomial
import Theorems.hex_f7.hex_48.Thm_GlobalTheory_LineForm_PolyId_eval_lhs
import Theorems.hex_98.hex_8a.Thm_GlobalTheory_LineForm_PolyId_eval_rhs
import Theorems.hex_be.hex_20.Thm_GlobalTheory_LineForm_PolyId_eq_zero_of_symm_real
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.LineForm
open GlobalTheory GlobalTheory.LineForm
open PolyId
namespace GlobalTheory.LineForm
theorem _root_.solution : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1),
    C ((-1) ^ j * (m.choose j : ℝ) / (m + j + 1 : ℝ)) * X 0 ^ (m - j) * hs (m + j) = pm m := by
  intro m
  rw [← sub_eq_zero]
  refine eq_zero_of_symm_real _ fun a b hab => ?_
  rw [map_sub, eval_lhs a b hab m, eval_rhs a b m, sub_self]
end GlobalTheory.LineForm
