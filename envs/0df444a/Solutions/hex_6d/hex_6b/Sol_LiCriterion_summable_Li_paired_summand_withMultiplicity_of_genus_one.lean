-- Prove2me | solution 1 for LiCriterion.summable_Li_paired_summand_withMultiplicity_of_genus_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T18:43:06.270992+00:00
-- url     : https://prove2.me/submissions/63be554c-caad-4d55-ac9c-b820969f1d69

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
import Theorems.hex_85.hex_18.Thm_LiCriterion_NontrivialZero_ne_one
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_d2.hex_33.Thm_LiCriterion_norm_core_le_const_mul_norm_sub_one_sq
import Theorems.hex_52.hex_63.Thm_LiCriterion_paired_liTerm_eq_core
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hgenus : Summable (fun i : XiZeroWithMultiplicity => (1 : ℝ) / ‖i.1.val‖ ^ 2)) (n : ℕ) :
    Summable (fun i : XiZeroWithMultiplicity => liPairedSummand n i.1) := by
  classical
  let m : ℕ := n + 1
  let K : ℝ := ∑ i ∈ Finset.range m, ((3 / 2 : ℝ) ^ i)
  let C : ℝ := ((2 : ℝ) ^ m) * K ^ 2
  have hsum_dom :
      Summable (fun i : XiZeroWithMultiplicity => C * ((1 : ℝ) / ‖i.1.val‖ ^ 2)) :=
    hgenus.const_smul C
  refine Summable.of_norm_bounded_eventually hsum_dom ?_
  have hsmall :
      ∀ᶠ i : XiZeroWithMultiplicity in Filter.cofinite,
        (1 : ℝ) / ‖i.1.val‖ ^ 2 ≤ (1 / 4 : ℝ) :=
    hgenus.tendsto_cofinite_zero.eventually_le_const (by norm_num : (0 : ℝ) < (1 / 4 : ℝ))
  filter_upwards [hsmall] with i hi
  let ρ : NontrivialZero := i.1
  let w : ℂ := (1 : ℂ) - (1 : ℂ) / ρ.val
  have hcore : liPairedSummand n ρ = core m w := by
    have h0 : (ρ.val : ℂ) ≠ 0 := NontrivialZero.ne_zero ρ
    have h1 : (ρ.val : ℂ) ≠ 1 := NontrivialZero.ne_one ρ
    have hA : liSummand n ρ = liTerm m w := by
      simp [liSummand, liTerm, w, m]
    have hA' : liSummand n (pairedZero ρ) = liTerm m ((1 : ℂ) - (1 : ℂ) / (1 - ρ.val)) := by
      simp [liSummand, liTerm, m, pairedZero_val]
    have hcore' : liTerm m w + liTerm m ((1 : ℂ) - (1 : ℂ) / (1 - ρ.val)) = core m w := by
      simpa [w] using (paired_liTerm_eq_core (m := m) (z := (ρ.val : ℂ)) h0 h1)
    simpa [liPairedSummand, hA, hA'] using hcore'
  have hw_sq : ‖w - 1‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have hw2 : ‖w - 1‖ ^ 2 = (1 : ℝ) / ‖ρ.val‖ ^ 2 := by
      have : w - 1 = -((1 : ℂ) / ρ.val) := by
        dsimp [w]
        ring
      calc
        ‖w - 1‖ ^ 2 = ‖-((1 : ℂ) / ρ.val)‖ ^ 2 := by simp [this]
        _ = ‖(1 : ℂ) / ρ.val‖ ^ 2 := by simp
        _ = ((1 : ℝ) / ‖ρ.val‖) ^ 2 := by simp
        _ = (1 : ℝ) / ‖ρ.val‖ ^ 2 := by simp
    have : ‖w - 1‖ ^ 2 ≤ (1 / 4 : ℝ) := by
      simpa [hw2] using hi
    have : ‖w - 1‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      simpa using (le_trans this (by norm_num : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ 2))
    exact this
  have hw : ‖w - 1‖ ≤ (1 / 2 : ℝ) := by
    have habs : |‖w - 1‖| ≤ |(1 / 2 : ℝ)| := (sq_le_sq).1 hw_sq
    simpa [abs_of_nonneg (norm_nonneg _)] using habs
  have hnorm_core : ‖core m w‖ ≤ ((2 : ℝ) ^ m) * K ^ 2 * ‖w - 1‖ ^ 2 := by
    have h := norm_core_le_const_mul_norm_sub_one_sq (m := m) (w := w) hw
    simpa [K, pow_two, mul_assoc, mul_left_comm, mul_comm] using h
  have hw2 : ‖w - 1‖ ^ 2 = (1 : ℝ) / ‖ρ.val‖ ^ 2 := by
    have : w - 1 = -((1 : ℂ) / ρ.val) := by
      dsimp [w]
      ring
    calc
      ‖w - 1‖ ^ 2 = ‖-((1 : ℂ) / ρ.val)‖ ^ 2 := by simp [this]
      _ = ‖(1 : ℂ) / ρ.val‖ ^ 2 := by simp
      _ = ((1 : ℝ) / ‖ρ.val‖) ^ 2 := by simp
      _ = (1 : ℝ) / ‖ρ.val‖ ^ 2 := by simp
  have : ‖liPairedSummand n i.1‖ ≤ C * ((1 : ℝ) / ‖i.1.val‖ ^ 2) := by
    calc
      ‖liPairedSummand n i.1‖ = ‖core m w‖ := by simp [ρ, hcore]
      _ ≤ ((2 : ℝ) ^ m) * K ^ 2 * ‖w - 1‖ ^ 2 := hnorm_core
      _ = C * ((1 : ℝ) / ‖i.1.val‖ ^ 2) := by
            simp [C, ρ, hw2]
  exact this
end LiCriterion
