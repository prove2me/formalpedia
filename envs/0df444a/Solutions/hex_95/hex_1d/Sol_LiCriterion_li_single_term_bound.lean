-- Prove2me | solution 1 for LiCriterion.li_single_term_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:13:44.793842+00:00
-- url     : https://prove2.me/submissions/86ca6af6-16a2-4313-9290-9f76123ed9bd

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
theorem _root_.solution (r₀ r : ℝ) (_hr₀ : 0 < r₀) (hr₀_lt_r : r₀ < r) (hr_lt_one : r < 1)
    (havoid : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ ρ : NontrivialZero, z ≠ 1 - 1/(ρ.val)) :
  ∃ C : ℝ, 0 < C ∧ ∀ ρ : NontrivialZero, ∀ z : ℂ,
    ‖z‖ < r₀ →
    ‖(1 / (1 - z) - 1 / (1 - 1/(ρ.val) - z))‖ ≤ C / ‖ρ.val‖ := by
  classical
  have hr₀_lt_one : r₀ < 1 := lt_trans hr₀_lt_r hr_lt_one
  have h_one_sub : 0 < 1 - r₀ := by linarith
  have h_r_sub : 0 < r - r₀ := by linarith
  let C : ℝ := (1 : ℝ) / ((1 - r₀) * (r - r₀))
  refine ⟨C, ?_, ?_⟩
  · have hden : 0 < (1 - r₀) * (r - r₀) := by positivity
    simpa [C] using (one_div_pos.mpr hden)
  · intro ρ z hz
    have hρ0 : (ρ.val : ℂ) ≠ 0 := NontrivialZero.ne_zero ρ
    have hz_le : ‖z‖ ≤ r₀ := le_of_lt hz
    -- Poles lie outside the larger ball, hence `r ≤ ‖1 - 1 / ρ‖`.
    have hpole_ge : r ≤ ‖(1 : ℂ) - (1 : ℂ) / ρ.val‖ := by
      have : ¬ ‖(1 : ℂ) - (1 : ℂ) / ρ.val‖ < r := by
        intro hlt
        have hmem :
            ((1 : ℂ) - (1 : ℂ) / ρ.val) ∈ Metric.ball (0 : ℂ) r := by
          simpa [Metric.mem_ball, dist_zero_right] using hlt
        exact (havoid ((1 : ℂ) - (1 : ℂ) / ρ.val) hmem ρ) (by simp)
      exact le_of_not_gt this
    -- Lower bounds on the two denominators.
    have hnorm_one_sub : (1 - r₀) ≤ ‖(1 : ℂ) - z‖ := by
      have htmp : (1 : ℝ) - ‖z‖ ≤ ‖(1 : ℂ) - z‖ := by
        simpa using (norm_sub_norm_le (1 : ℂ) z)
      have hle : (1 : ℝ) - r₀ ≤ (1 : ℝ) - ‖z‖ := by linarith
      exact le_trans hle htmp
    have hnorm_pole_sub : (r - r₀) ≤ ‖((1 : ℂ) - (1 : ℂ) / ρ.val) - z‖ := by
      have htmp :
          ‖(1 : ℂ) - (1 : ℂ) / ρ.val‖ - ‖z‖ ≤ ‖((1 : ℂ) - (1 : ℂ) / ρ.val) - z‖ := by
        simpa using (norm_sub_norm_le ((1 : ℂ) - (1 : ℂ) / ρ.val) z)
      have hle : (r - r₀) ≤ ‖(1 : ℂ) - (1 : ℂ) / ρ.val‖ - ‖z‖ := by linarith
      exact le_trans hle htmp
    have h₁ : (1 : ℂ) - z ≠ 0 := by
      have : 0 < ‖(1 : ℂ) - z‖ := lt_of_lt_of_le h_one_sub hnorm_one_sub
      exact (norm_pos_iff.mp this)
    have h₂ : (1 : ℂ) - (1 : ℂ) / ρ.val - z ≠ 0 := by
      have : 0 < ‖((1 : ℂ) - (1 : ℂ) / ρ.val) - z‖ := lt_of_lt_of_le h_r_sub hnorm_pole_sub
      have : ((1 : ℂ) - (1 : ℂ) / ρ.val) - z ≠ 0 := (norm_pos_iff.mp this)
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
    -- Clearing denominators introduces an extra factor `ρ - 1 - z*ρ`; supply its nonvanishing.
    have h₂mul : ρ.val - 1 - z * ρ.val ≠ 0 := by
      have hmul : ((1 : ℂ) - (1 : ℂ) / ρ.val - z) * ρ.val ≠ 0 := mul_ne_zero h₂ hρ0
      have heq : ((1 : ℂ) - (1 : ℂ) / ρ.val - z) * ρ.val = ρ.val - 1 - z * ρ.val := by
        field_simp [hρ0]
      intro h
      have : ((1 : ℂ) - (1 : ℂ) / ρ.val - z) * ρ.val = 0 := by
        calc
          ((1 : ℂ) - (1 : ℂ) / ρ.val - z) * ρ.val = ρ.val - 1 - z * ρ.val := heq
          _ = 0 := h
      exact hmul this
    have hdiff :
        (1 / ((1 : ℂ) - z) - 1 / ((1 : ℂ) - (1 : ℂ) / ρ.val - z)) =
          (-(1 / ρ.val)) / (((1 : ℂ) - z) * ((1 : ℂ) - (1 : ℂ) / ρ.val - z)) := by
      field_simp [h₁, h₂, hρ0, h₂mul]
      ring_nf
    have hprod_le :
        (1 - r₀) * (r - r₀) ≤ ‖(1 : ℂ) - z‖ * ‖(1 : ℂ) - (1 : ℂ) / ρ.val - z‖ := by
      have hB : (r - r₀) ≤ ‖(1 : ℂ) - (1 : ℂ) / ρ.val - z‖ := by
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hnorm_pole_sub
      exact mul_le_mul hnorm_one_sub hB (by linarith [h_r_sub]) (by exact norm_nonneg _)
    have hrecip :
        (1 : ℝ) / (‖(1 : ℂ) - z‖ * ‖(1 : ℂ) - (1 : ℂ) / ρ.val - z‖)
          ≤ (1 : ℝ) / ((1 - r₀) * (r - r₀)) :=
      one_div_le_one_div_of_le (by positivity : 0 < (1 - r₀) * (r - r₀)) hprod_le
    have hmul :=
      mul_le_mul_of_nonneg_left hrecip (norm_nonneg ((1 : ℂ) / ρ.val))
    calc
      ‖(1 / (1 - z) - 1 / (1 - 1/(ρ.val) - z))‖
          = ‖(1 / ((1 : ℂ) - z) - 1 / ((1 : ℂ) - (1 : ℂ) / ρ.val - z))‖ := by simp
      _ = ‖(-(1 / ρ.val)) / (((1 : ℂ) - z) * ((1 : ℂ) - (1 : ℂ) / ρ.val - z))‖ := by
          simpa using congrArg (fun w : ℂ => ‖w‖) hdiff
      _ = ‖(1 : ℂ) / ρ.val‖ / (‖(1 : ℂ) - z‖ * ‖(1 : ℂ) - (1 : ℂ) / ρ.val - z‖) := by
          simp
      _ = ‖(1 : ℂ) / ρ.val‖ *
            ((1 : ℝ) / (‖(1 : ℂ) - z‖ * ‖(1 : ℂ) - (1 : ℂ) / ρ.val - z‖)) := by
          simp [div_eq_mul_inv]
      _ ≤ ‖(1 : ℂ) / ρ.val‖ * ((1 : ℝ) / ((1 - r₀) * (r - r₀))) := by
          simpa [mul_left_comm, mul_comm] using hmul
      _ = C / ‖ρ.val‖ := by
          simp [C, div_eq_mul_inv, mul_left_comm, mul_comm]
end LiCriterion
