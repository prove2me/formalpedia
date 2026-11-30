-- Prove2me | solution 1 for BernoulliLSI.twoPointEntropyCoord_last_eq_twoPointEntropyLast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:27:14.267324+00:00
-- url     : https://prove2.me/submissions/327e19ac-e177-4e9a-b64e-9142989dbdab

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
import Theorems.hex_42.hex_59.Thm_BernoulliLSI_flipCoord_last_snoc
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
theorem _root_.solution {n : ℕ} (h : (Fin (n+1) → Bool) → ℝ)
    (ε' : Fin n → Bool) (b : Bool) :
    twoPointEntropyCoord (Fin.last n) h (Fin.snoc ε' b) =
    twoPointEnt ((h (Fin.snoc ε' true))^2) ((h (Fin.snoc ε' false))^2) := by
  simp only [twoPointEntropyCoord, twoPointEnt]
  cases b <;> simp only [flipCoord_last_snoc, Bool.not_true, Bool.not_false]
  -- Both goals are equal by commutativity of + (order of true/false swapped)
  all_goals simp only [add_comm (h (Fin.snoc ε' true) ^ 2 * _), add_comm (h (Fin.snoc ε' true) ^ 2)]
end BernoulliLSI
