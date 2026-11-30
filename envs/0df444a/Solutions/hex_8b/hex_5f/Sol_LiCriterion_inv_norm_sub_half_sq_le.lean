-- Prove2me | solution 1 for LiCriterion.inv_norm_sub_half_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:43:04.74557+00:00
-- url     : https://prove2.me/submissions/b99cc45b-4671-4179-bf07-59137b49a3e4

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
theorem _root_.solution (ρ : NontrivialZero) (hρ : (1 : ℝ) ≤ ‖ρ.val‖) :
    (1 : ℝ) / ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ ^ 2 ≤ (4 : ℝ) * ((1 : ℝ) / ‖ρ.val‖ ^ 2) := by
  have hden_ge0 : (‖ρ.val‖ : ℝ) - (1 / 2 : ℝ) ≤ ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ := by
    simpa using (norm_sub_norm_le (ρ.val : ℂ) (1 / 2 : ℂ))
  have hden_ge : (‖ρ.val‖ : ℝ) / 2 ≤ ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ := by
    have : (‖ρ.val‖ : ℝ) / 2 ≤ (‖ρ.val‖ : ℝ) - (1 / 2 : ℝ) := by linarith [hρ]
    exact le_trans this hden_ge0
  have hden_sq : ((‖ρ.val‖ : ℝ) / 2) ^ 2 ≤ ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ ^ 2 := by
    have hC_nonneg : 0 ≤ (‖ρ.val‖ : ℝ) / 2 := by positivity
    have hD_nonneg : 0 ≤ ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ := by positivity
    simpa [pow_two] using mul_le_mul hden_ge hden_ge hC_nonneg hD_nonneg
  have hpos_rho_sq : 0 < (‖ρ.val‖ : ℝ) ^ 2 := by
    have hpos_rho : 0 < (‖ρ.val‖ : ℝ) := norm_pos_iff.2 (NontrivialZero.ne_zero ρ)
    have : 0 < (‖ρ.val‖ : ℝ) * (‖ρ.val‖ : ℝ) := by positivity
    simpa [pow_two] using this
  have hrecip :
      (1 : ℝ) / ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ ^ 2 ≤ (1 : ℝ) / (((‖ρ.val‖ : ℝ) / 2) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) hden_sq
  have hsimp :
      (1 : ℝ) / (((‖ρ.val‖ : ℝ) / 2) ^ 2) = (4 : ℝ) * ((1 : ℝ) / ‖ρ.val‖ ^ 2) := by
    field_simp [hpos_rho_sq.ne']
    norm_num
  simpa [hsimp] using hrecip
end LiCriterion
