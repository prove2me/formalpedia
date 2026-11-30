-- Prove2me | solution 1 for LiCriterion.genus_one_of_weighted_genus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:42:24.877002+00:00
-- url     : https://prove2.me/submissions/97a722ad-5ce6-4878-ae2b-ca68334a1831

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
import Theorems.hex_bb.hex_d8.Thm_LiCriterion_xi_zeros_are_nontrivial_zeros
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_fc.hex_ae.Thm_XiZeros_xi_zeros_are_nontrivial_zeros
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hgenus : Summable
      (fun ρ : NontrivialZero => (analyticOrderNatAt riemannXi ρ.val : ℝ) / ‖ρ.val‖ ^ 2)) :
    Summable (fun ρ : NontrivialZero => (1 : ℝ) / ‖ρ.val‖ ^ 2) := by
  have hmult_ge_one : ∀ ρ : NontrivialZero, 1 ≤ analyticOrderNatAt riemannXi ρ.val := by
    intro ρ
    have hρ_zero : riemannXi ρ.val = 0 :=
      (xi_zeros_are_nontrivial_zeros (s := ρ.val)).2 ⟨ρ, rfl⟩
    have hρ_analytic : AnalyticAt ℂ riemannXi ρ.val := xi_entire.analyticAt ρ.val
    have hρ_orderAt_ne_zero : analyticOrderAt riemannXi ρ.val ≠ 0 :=
      (hρ_analytic.analyticOrderAt_ne_zero).2 hρ_zero
    have hρ_orderNat_ne_zero : analyticOrderNatAt riemannXi ρ.val ≠ 0 := by
      intro hzero
      exact hρ_orderAt_ne_zero
        (by
          simpa [hzero] using
            (Nat.cast_analyticOrderNatAt (analyticOrderAt_riemannXi_ne_top ρ.val)).symm)
    exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero hρ_orderNat_ne_zero)
  have hle :
      ∀ ρ : NontrivialZero,
        (1 : ℝ) / ‖ρ.val‖ ^ 2 ≤
          (analyticOrderNatAt riemannXi ρ.val : ℝ) / ‖ρ.val‖ ^ 2 := by
    intro ρ
    have hmult_ge_one' : (1 : ℝ) ≤ analyticOrderNatAt riemannXi ρ.val := by
      exact_mod_cast hmult_ge_one ρ
    have hnorm_pos : 0 < ‖ρ.val‖ := norm_pos_iff.2 ρ.ne_zero
    have hnorm_sq_pos : 0 < ‖ρ.val‖ ^ 2 := by positivity
    exact (div_le_div_iff_of_pos_right hnorm_sq_pos).2 hmult_ge_one'
  exact hgenus.of_nonneg_of_le (fun ρ => by positivity) hle
end LiCriterion
