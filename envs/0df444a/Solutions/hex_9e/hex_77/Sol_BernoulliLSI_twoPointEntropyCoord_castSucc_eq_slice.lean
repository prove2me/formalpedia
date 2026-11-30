-- Prove2me | solution 1 for BernoulliLSI.twoPointEntropyCoord_castSucc_eq_slice
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:25:15.887145+00:00
-- url     : https://prove2.me/submissions/9d808a9c-3abd-4d11-a898-18722d90f3ac

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Function.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI
import Theorems.hex_4d.hex_0f.Thm_BernoulliLSI_flipCoord_castSucc_snoc
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero


attribute [local simp] BernoulliLSI.jensenGap_self

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}
namespace BernoulliLSI
theorem _root_.solution {n : ℕ} (j : Fin n)
    (h : (Fin (n+1) → Bool) → ℝ) (ε' : Fin n → Bool) (b : Bool) :
    twoPointEntropyCoord (Fin.castSucc j) h (Fin.snoc ε' b) =
    twoPointEntropyCoord j (if b then sliceTrue h else sliceFalse h) ε' := by
  cases b
  · -- false case: if false = true then ... else ... becomes sliceFalse
    simp only [twoPointEntropyCoord, flipCoord_castSucc_snoc, sliceFalse,
               Bool.false_eq_true, if_false]
  · -- true case: if true = true then ... else ... becomes sliceTrue
    simp only [twoPointEntropyCoord, flipCoord_castSucc_snoc, sliceTrue, if_true]
end BernoulliLSI
