-- Prove2me | solution 1 for GlobalTheory.FlagCurve.coeff_curveCl_win
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:04:05.319927+00:00
-- url     : https://prove2.me/submissions/25cd10f8-2b4c-4503-b7ea-eed829502546

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumPowMulFactorialStatement
import Definitions.hex_3e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardCrossingSetEqGrassmannianDimStatement
import Definitions.hex_d9.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLowPolyEqNegSumCrossingStatement
import Definitions.hex_8a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLambdaEqTwoSumCrossingStatement
import Definitions.hex_b7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPointStatement
import Definitions.hex_ff.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockFormCurveClassDegreeSum
import Theorems.hex_5e.hex_9c.Thm_GlobalTheory_FlagCurve_disjoint_win_cr
import Theorems.hex_de.hex_cb.Thm_GlobalTheory_FlagCurve_coeff_mono_sum_pow_mul
import Theorems.hex_38.hex_76.Thm_GlobalTheory_FlagCurve_card_crSet
import Theorems.hex_d4.hex_2e.Thm_GlobalTheory_FlagCurve_sum_powersetCard_pred
import Theorems.hex_e0.hex_43.Thm_GlobalTheory_FlagCurve_erase_sdiff_erase
import Theorems.hex_11.hex_41.Thm_GlobalTheory_FlagCurve_erase_inter_of_mem_left
import Theorems.hex_8d.hex_7d.Thm_GlobalTheory_FlagCurve_toForm_curveCl
import Theorems.hex_ef.hex_d8.Thm_GlobalTheory_MultinomCoeff_coeff_mono_sum_pow_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
noncomputable section
open GlobalTheory GlobalTheory.FlagCurve
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.FlagCurve
theorem _root_.solution (N j : ℕ) (hj : j ≤ N) (hne : (crSet ι N j).Nonempty) {p : ι × Fin N × Fin N}
    (hp : p ∈ winSet ι N j) :
    coeff (mono ((winSet ι N j ∪ crSet ι N j).erase p)) (toForm (curveCl ι N j) : FormPol ι N) =
      2 ^ (dimGr ι N j - 1) * ((dimGr ι N j - 1).factorial : ℝ) *
        ∑ q ∈ crSet ι N j, coeff (mono (insert q ((winSet ι N j).erase p))) (toForm (fibPt ι N j)) := by
  rw [toForm_curveCl, coeff_C_mul, coeff_mono_sum_pow_mul,
    erase_inter_of_mem_left (disjoint_win_cr N j) hp, ← card_crSet N j hj, sum_powersetCard_pred _ hne,
    mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [erase_sdiff_erase (disjoint_win_cr N j) hp hq]
end GlobalTheory.FlagCurve
