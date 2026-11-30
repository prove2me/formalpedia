-- Prove2me | solution 1 for BernoulliLSI.twoPointEnt_midpoint_convex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:28:53.987188+00:00
-- url     : https://prove2.me/submissions/31d5dfbf-e435-40d5-ae90-927efa957a20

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
import Theorems.hex_bf.hex_44.Thm_BernoulliLSI_twoPointEnt_eq_jensenGap
import Theorems.hex_b6.hex_e5.Thm_BernoulliLSI_jensenGap_joint_convex

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}
namespace BernoulliLSI
theorem _root_.solution (a₀ a₁ b₀ b₁ : ℝ)
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) :
    twoPointEnt ((a₀ + a₁) / 2) ((b₀ + b₁) / 2) ≤
    (twoPointEnt a₀ b₀ + twoPointEnt a₁ b₁) / 2 := by
  -- Rewrite in terms of Jensen gap
  rw [twoPointEnt_eq_jensenGap, twoPointEnt_eq_jensenGap, twoPointEnt_eq_jensenGap]
  -- Apply the joint convexity of Jensen gap
  have h := jensenGap_joint_convex a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁
  -- h: 2 * jensenGap ((a₀+a₁)/2) ((b₀+b₁)/2) ≤ jensenGap a₀ b₀ + jensenGap a₁ b₁
  linarith
end BernoulliLSI
