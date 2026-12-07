-- Prove2me | solution 2 for BernoulliLSI.card_fin_bool
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:43.123549+00:00
-- url     : https://prove2.me/submissions/b866cffa-8853-4050-9236-81ba69247bfa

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
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}
theorem solution (n : ℕ) : Finset.card (Finset.univ : Finset (Fin n → Bool)) = 2^n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
