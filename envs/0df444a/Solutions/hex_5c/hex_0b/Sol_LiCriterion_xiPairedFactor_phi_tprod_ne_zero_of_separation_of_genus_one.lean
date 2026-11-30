-- Prove2me | solution 1 for LiCriterion.xiPairedFactor_phi_tprod_ne_zero_of_separation_of_genus_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:41.809139+00:00
-- url     : https://prove2.me/submissions/303138c8-86f8-4bf2-9ed0-7230435b77bf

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
import Theorems.hex_80.hex_80.Thm_LiCriterion_xiPairedFactor_phi_ne_zero_of_separation
import Theorems.hex_86.hex_ff.Thm_LiCriterion_xiPairedFactor_phi_norm_sub_one_le_eventually_of_genus_one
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
    (hgenus : Summable (fun ρ : NontrivialZero => (1 : ℝ) / ‖ρ.val‖ ^ 2))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r)
    (hzavoid : ∀ ρ : NontrivialZero, z ≠ 1 - 1 / (ρ.val : ℂ)) :
    (∏' ρ : NontrivialZero, xiPairedFactor ρ (1 / (1 - z))) ≠ 0 := by
  classical
  let g : NontrivialZero → ℂ := fun ρ => xiPairedFactor ρ (1 / (1 - z)) - 1
  let C : ℝ := (4 * ((1 / (1 - r) + (1 / 2 : ℝ)) ^ 2))
  have hdom : Summable (fun ρ : NontrivialZero => C * ((1 : ℝ) / ‖ρ.val‖ ^ 2)) :=
    hgenus.mul_left C
  have hbound :
      ∀ᶠ ρ : NontrivialZero in Filter.cofinite, ‖g ρ‖ ≤ C * ((1 : ℝ) / ‖ρ.val‖ ^ 2) := by
    simpa [g, C] using
      (xiPairedFactor_phi_norm_sub_one_le_eventually_of_genus_one
        (r := r) hr_lt_one hgenus (z := z) hz)
  have hsum : Summable (fun ρ : NontrivialZero => ‖g ρ‖) := by
    refine Summable.of_norm_bounded_eventually hdom ?_
    filter_upwards [hbound] with ρ hρ
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (g ρ))] using hρ
  have hz1 : z ≠ (1 : ℂ) := by
    intro hz1
    have hz_norm : ‖z‖ < 1 := by
      have : ‖z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      exact lt_of_lt_of_le this hr_lt_one.le
    exact (ne_of_lt hz_norm) (by simp [hz1])
  have hterm_ne : ∀ ρ : NontrivialZero, (1 : ℂ) + g ρ ≠ 0 := by
    intro ρ
    have hfac : xiPairedFactor ρ (1 / (1 - z)) ≠ 0 :=
      xiPairedFactor_phi_ne_zero_of_separation (z := z) hz1 hzavoid ρ
    have : (1 : ℂ) + g ρ = xiPairedFactor ρ (1 / (1 - z)) := by
      simp [g]
    simpa [this] using hfac
  have hprod_ne : (∏' ρ : NontrivialZero, ((1 : ℂ) + g ρ)) ≠ 0 :=
    _root_.tprod_one_add_ne_zero_of_summable (ι := NontrivialZero) (R := ℂ)
      (f := g) (hf := hterm_ne) (hu := hsum)
  have hprod_eq :
      (∏' ρ : NontrivialZero, ((1 : ℂ) + g ρ)) =
        ∏' ρ : NontrivialZero, xiPairedFactor ρ (1 / (1 - z)) := by
    refine tprod_congr ?_
    intro ρ
    simp [g]
  simpa [hprod_eq] using hprod_ne
end LiCriterion
