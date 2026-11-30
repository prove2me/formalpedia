-- Prove2me | solution 1 for LiCriterion.xiPairedLinearFactor_phi_differentiableOn_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:03:06.413153+00:00
-- url     : https://prove2.me/submissions/4a69a205-55fe-4da3-ad3e-39c5b9414a6f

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
import Theorems.hex_3e.hex_c4.Thm_LiCriterion_xiPairedLinearFactor_differentiable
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
theorem _root_.solution {r : ℝ} (hr_lt_one : r < 1)
    (ρ : NontrivialZero) :
    DifferentiableOn ℂ (fun z : ℂ => xiPairedLinearFactor ρ (1 / (1 - z)))
      (Metric.ball (0 : ℂ) r) := by
  intro z hz
  have hz' : ‖z‖ < 1 := by
    have : ‖z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    exact lt_of_lt_of_le this hr_lt_one.le
  have hz_ne_one : z ≠ 1 := by
    intro hz1
    have : ¬ (‖z‖ : ℝ) < 1 := by simp [hz1]
    exact this hz'
  have h_sub_ne : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz_ne_one.symm
  have h_inv_diff : DifferentiableAt ℂ (fun w : ℂ => 1 / (1 - w)) z := by
    apply DifferentiableAt.div
    · exact differentiableAt_const (c := (1 : ℂ))
    · exact (DifferentiableAt.sub (differentiableAt_const (c := (1 : ℂ))) differentiableAt_id)
    · exact h_sub_ne
  have h_pf_at : DifferentiableAt ℂ (xiPairedLinearFactor ρ) (1 / (1 - z)) :=
    (xiPairedLinearFactor_differentiable ρ).differentiableAt
  exact (h_pf_at.comp z h_inv_diff).differentiableWithinAt
end LiCriterion
