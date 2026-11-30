-- Prove2me | solution 1 for GlobalTheory.FlagCurve.blkForm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:27:02.94824+00:00
-- url     : https://prove2.me/submissions/28b5fd7f-2046-4dd4-a83c-7327782be1c2

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumPowMulFactorialStatement
import Definitions.hex_3e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardCrossingSetEqGrassmannianDimStatement
import Definitions.hex_d9.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLowPolyEqNegSumCrossingStatement
import Definitions.hex_8a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLambdaEqTwoSumCrossingStatement
import Definitions.hex_b7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPointStatement
import Definitions.hex_ff.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockFormCurveClassDegreeSum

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
theorem _root_.solution (N j : ℕ) (τ : ι) :
    (blkForm j τ : FormPol ι N) = ∑ s ∈ (winSet ι N j).filter (fun s => s.1 = τ), X s := by
  rw [Finset.sum_filter]
  unfold winSet blkForm
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single τ]
  · rw [Fintype.sum_prod_type]
    simp
  · intro τ' _ hτ'
    simp [hτ']
  · simp
end GlobalTheory.FlagCurve
