-- Prove2me | solution 1 for LiCriterion.eventually_le_norm_of_summable_inv_norm_sq_withMultiplicity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:37:23.639231+00:00
-- url     : https://prove2.me/submissions/ead8eac0-bcce-4248-94ca-85c99aafdc64

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import Definitions.hex_ad.hex_7c.Def_Lc_XiZeros
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
import Definitions.hex_a4.hex_43.Def_Lc_LiCriterion_Pringsheim
import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Theorems.hex_9a.hex_4d.Thm_LiCriterion_NontrivialZero_ne_zero
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hgenus : Summable (fun i : XiZeroWithMultiplicity => (1 : ℝ) / ‖i.1.val‖ ^ 2))
    {R : ℝ} (hR : 0 < R) :
    ∀ᶠ i : XiZeroWithMultiplicity in Filter.cofinite, R ≤ ‖i.1.val‖ := by
  have ht :
      Filter.Tendsto (fun i : XiZeroWithMultiplicity => (1 : ℝ) / ‖i.1.val‖ ^ 2) cofinite (𝓝 0) :=
    hgenus.tendsto_cofinite_zero
  have hεpos : 0 < (1 : ℝ) / R ^ 2 := by positivity
  have hsmall :
      ∀ᶠ i : XiZeroWithMultiplicity in Filter.cofinite, (1 : ℝ) / ‖i.1.val‖ ^ 2 < (1 : ℝ) / R ^ 2 :=
    (tendsto_order.1 ht).2 _ hεpos
  filter_upwards [hsmall] with i hi
  have hpos : 0 < ‖i.1.val‖ := norm_pos_iff.2 (NontrivialZero.ne_zero i.1)
  have hpos_sq : 0 < ‖i.1.val‖ ^ 2 := by positivity
  have hRpos_sq : 0 < R ^ 2 := by positivity
  refine le_of_not_gt ?_
  intro hlt
  have hsq_lt : ‖i.1.val‖ ^ 2 < R ^ 2 := by
    have habs : |‖i.1.val‖| < |R| := by
      simpa [abs_of_nonneg (norm_nonneg _), abs_of_pos hR] using hlt
    simpa using (sq_lt_sq.2 habs)
  have hcontra : (1 : ℝ) / R ^ 2 < (1 : ℝ) / ‖i.1.val‖ ^ 2 :=
    one_div_lt_one_div_of_lt hpos_sq hsq_lt
  exact (lt_asymm hi hcontra).elim
end LiCriterion
