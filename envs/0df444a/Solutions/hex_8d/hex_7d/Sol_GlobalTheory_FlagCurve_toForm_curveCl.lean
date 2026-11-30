-- Prove2me | solution 1 for GlobalTheory.FlagCurve.toForm_curveCl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:44:50.625378+00:00
-- url     : https://prove2.me/submissions/25b8cb7b-67c2-497e-94fb-6e07c5a27459

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumPowMulFactorialStatement
import Definitions.hex_3e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardCrossingSetEqGrassmannianDimStatement
import Definitions.hex_d9.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLowPolyEqNegSumCrossingStatement
import Definitions.hex_8a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLambdaEqTwoSumCrossingStatement
import Definitions.hex_b7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPointStatement
import Definitions.hex_ff.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockFormCurveClassDegreeSum
import Theorems.hex_d2.hex_bb.Thm_GlobalTheory_FlagCurve_toForm_lamA_eq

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
theorem _root_.solution (N j : ℕ) :
    (toForm (curveCl ι N j) : FormPol ι N) =
      C (2 ^ (dimGr ι N j - 1)) * ((∑ s ∈ crSet ι N j, X s) ^ (dimGr ι N j - 1) * toForm (fibPt ι N j)) := by
  have : (toForm (curveCl ι N j) : FormPol ι N) =
      toForm (lamA ι N j) ^ (dimGr ι N j - 1) * toForm (fibPt ι N j) := by
    simp only [curveCl, toForm, map_mul, map_pow]
  rw [this, toForm_lamA_eq, mul_pow, mul_assoc]
  congr 1
  rw [map_pow, map_ofNat]
end GlobalTheory.FlagCurve
