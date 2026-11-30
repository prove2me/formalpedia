-- Prove2me | solution 1 for LiCriterion.inv_norm_mul_pairedZero_le_of_two_le_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:42:23.391722+00:00
-- url     : https://prove2.me/submissions/b33c5fc8-72c1-4d2a-80ae-1443e7ce9447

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
theorem _root_.solution (ρ : NontrivialZero)
    (hρ : (2 : ℝ) ≤ ‖ρ.val‖) :
    (1 : ℝ) / ‖(ρ.val : ℂ) * (pairedZero ρ).val‖ ≤
      (2 : ℝ) * ((1 : ℝ) / ‖ρ.val‖ ^ 2) := by
  have hpair_lower : ‖ρ.val‖ / 2 ≤ ‖(pairedZero ρ).val‖ := by
    have hsub : ‖(ρ.val : ℂ)‖ - ‖(1 : ℂ)‖ ≤ ‖(ρ.val : ℂ) - 1‖ := by
      simpa using (norm_sub_norm_le (ρ.val : ℂ) (1 : ℂ))
    have hhalf : ‖ρ.val‖ / 2 ≤ ‖ρ.val‖ - 1 := by
      nlinarith
    calc
      ‖ρ.val‖ / 2 ≤ ‖ρ.val‖ - 1 := hhalf
      _ = ‖(ρ.val : ℂ)‖ - ‖(1 : ℂ)‖ := by norm_num
      _ ≤ ‖(ρ.val : ℂ) - 1‖ := hsub
      _ = ‖(pairedZero ρ).val‖ := by
            simp [pairedZero_val, norm_sub_rev]
  have hprod_lower :
      ‖ρ.val‖ * (‖ρ.val‖ / 2) ≤ ‖(ρ.val : ℂ) * (pairedZero ρ).val‖ := by
    calc
      ‖ρ.val‖ * (‖ρ.val‖ / 2) ≤ ‖ρ.val‖ * ‖(pairedZero ρ).val‖ := by
        gcongr
      _ = ‖(ρ.val : ℂ) * (pairedZero ρ).val‖ := by
            simp
  have hρnorm_pos : 0 < ‖ρ.val‖ := norm_pos_iff.2 ρ.ne_zero
  have hbase_pos : 0 < ‖ρ.val‖ * (‖ρ.val‖ / 2) := by positivity
  have hrecip :
      (1 : ℝ) / ‖(ρ.val : ℂ) * (pairedZero ρ).val‖ ≤
        (1 : ℝ) / (‖ρ.val‖ * (‖ρ.val‖ / 2)) :=
    one_div_le_one_div_of_le hbase_pos hprod_lower
  have hnorm_ne : ‖ρ.val‖ ≠ 0 := by exact ne_of_gt hρnorm_pos
  calc
    (1 : ℝ) / ‖(ρ.val : ℂ) * (pairedZero ρ).val‖
        ≤ (1 : ℝ) / (‖ρ.val‖ * (‖ρ.val‖ / 2)) := hrecip
    _ = (2 : ℝ) * ((1 : ℝ) / ‖ρ.val‖ ^ 2) := by
          field_simp [hnorm_ne]
end LiCriterion
