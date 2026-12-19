-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.actual_cyclic_alignment_lower
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T23:38:17.174483+00:00
-- url     : https://prove2.me/submissions/dfaa1512-e037-4c89-b476-9b85d1fd04b7

import Definitions.hex_a3.hex_a7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceTemplateDefinitions
import Definitions.hex_dc.hex_a1.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_Affine
import Definitions.hex_33.hex_51.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_Costs
import Definitions.hex_c4.hex_ec.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_ReferenceUnit
import Definitions.hex_e8.hex_d7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_Reflection
import Definitions.hex_89.hex_6e.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_ReferenceData
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Definitions.hex_1b.hex_9c.Def_HlawkaSchatten_ScalarBregman
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Theorems.hex_cf.hex_f2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cyclicReference_norms
import Theorems.hex_6d.hex_e2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normSupportDefect_nonneg
import Theorems.hex_d5.hex_bb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normalized_reference_rows
import Theorems.hex_d3.hex_fa.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_positiveReferenceUnit_data
import Theorems.hex_bb.hex_a0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_reflectCoordinate_norm
import Theorems.hex_99.hex_f6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_rpow
import Theorems.hex_10.hex_01.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_smul
import Theorems.hex_65.hex_c3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_powerGradient_neg

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.SourceTemplate Set
private theorem normalized_reference_input_length {p tau mu : ℝ} (hp : 2 < p)
    (ht : tau ∈ Ioo (1/2 : ℝ) 1) :
    (normalizedModel p tau mu).nStar = cyclicReferenceInputLength p tau := by
  have ht0 : 0 < tau := by linarith only [ht.1]
  have ht2 : tau < 2 := by linarith only [ht.2]
  let cy := normalizedModel p tau mu
  let Y := projectionStar cy.u cy.d (0 : Fin 3)
  have hY : reflectCoordinate 0 Y = positiveReferenceUnit p tau 0 := by
    ext m
    by_cases hm : m=0 <;>
      simp [reflectCoordinate, Y, cy, projectionStar, positiveReferenceUnit, normalizedModel, hm]
  have hunit : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p Y = 1 := by
    rw [← reflectCoordinate_norm p 0 Y, hY]
    change _root_.HlawkaSchatten.DiagonalConstruction.powerSum p (positiveReferenceUnit p tau 0)^(1/p) = 1
    rw [(positiveReferenceUnit_data (by linarith only [hp] : 0 < p) ht0 ht.2.le 0).2.1,
      Real.one_rpow]
  have hnstar : 0 < cy.nStar := by
    change 0 < (3 : ℝ)^(-1/p)/((2-tau)*(2+tau^p)^(-1/p))
    exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (mul_pos (by linarith only [ht.2]) (Real.rpow_pos_of_pos (by positivity) _))
  have hn : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (cy.nStar • Y) = cy.nStar := by
    rw [lpNorm_smul (by linarith only [hp] : 0 < p), hunit, abs_of_pos hnstar, mul_one]
  rw [normalized_reference_rows (p := p) (mu := mu) ht0 ht2 0] at hn
  exact hn.symm.trans ((cyclicReference_norms hp ht).2.2.2.2.2.1 0)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem alignment_gradient_nonnegative {p x : ℝ} (hp : 2 < p) (hx : 0 ≤ x) :
    _root_.HlawkaSchatten.powerGradient p x = x^(p-1) := by
  rw [_root_.HlawkaSchatten.powerGradient, abs_of_nonneg hx,
    ← Real.rpow_add_one' hx (show p-2+1 ≠ 0 by linarith only [hp])]
  congr 1
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem unit_signed_support_lower {p u d : ℝ} (hp : 2 < p) (hd : 0 ≤ d) (hdu : d ≤ u)
    (U : Fin 3 → ℝ) (hU : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p U = 1) (i : Fin 3)
    (hdiag : U i ≤ 0) (hother : ∀ m, m ≠ i → 0 ≤ U m) :
    d ≤ ∑ m, _root_.HlawkaSchatten.powerGradient p (U m)*projectionStar u d i m := by
  have hp0 : 0 < p := by linarith only [hp]
  have hsum : (∑ m : Fin 3, |U m|^p) = 1 := hU
  have hbound (m : Fin 3) : |U m| ≤ 1 := by
    have hh := Finset.single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg (U j)) p)
      (Finset.mem_univ m)
    rw [hsum] at hh
    apply (Real.rpow_le_rpow_iff (abs_nonneg _) zero_le_one hp0).mp
    simpa only [Real.one_rpow] using hh
  have he (m : Fin 3) : _root_.HlawkaSchatten.powerGradient p (U m)*projectionStar u d i m =
      (if m=i then d else u)*|U m|^(p-1) := by
    by_cases hm : m=i
    · have hx : U m ≤ 0 := by simpa only [hm] using hdiag
      have hxe : U m = -|U m| := by rw [abs_of_nonpos hx]; ring
      simp only [projectionStar, if_pos hm]
      rw [hxe, powerGradient_neg, alignment_gradient_nonnegative hp (abs_nonneg _)]
      simp only [abs_neg, abs_abs]
      ring
    · have hx := hother m hm
      simp only [projectionStar, if_neg hm]
      rw [alignment_gradient_nonnegative hp hx, abs_of_nonneg hx]
      ring
  have hpoint (m : Fin 3) : d*|U m|^p ≤ _root_.HlawkaSchatten.powerGradient p (U m)*projectionStar u d i m := by
    have hexp := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (U m)) (hbound m)
      (by linarith only [hp] : 0 ≤ p-1) (by linarith : p-1 ≤ p)
    have hcoeff : d ≤ if m=i then d else u := by
      split_ifs
      · exact le_rfl
      · exact hdu
    calc
      _ ≤ d*|U m|^(p-1) := mul_le_mul_of_nonneg_left hexp hd
      _ ≤ (if m=i then d else u)*|U m|^(p-1) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (abs_nonneg _) _)
      _ = _ := (he m).symm
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun m _ => hpoint m)
  rw [← Finset.mul_sum, hsum, mul_one] at hh
  exact hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.SourceTemplate Set
private theorem alignment_normalized_unit {p : ℝ} (hp : 0 < p) (v : Fin 3 → ℝ)
    (hv : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p (fun m => v m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) = 1 := by
  change (∑ m : Fin 3, |v m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v|^p) = 1
  simp only [abs_div, abs_of_pos hv, Real.div_rpow (abs_nonneg _) hv.le]
  rw [← Finset.sum_div]
  have hs : (∑ m : Fin 3, |v m|^p) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v^p := by
    simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp v).symm
  rw [hs, div_self (Real.rpow_pos_of_pos hv p).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.SourceTemplate Set
theorem _root_.solution {p tau : ℝ} (hp : 2 < p)
    (ht : tau ∈ Ioo (1/2 : ℝ) 1) (X : SharpTriple p)
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m) :
    3*(normalizedModel p tau 0).nStar*(normalizedModel p tau 0).d-1 ≤
      comparisonAlignment p X (cyclicReference p tau) := by
  let cy := normalizedModel p tau 0
  have hp0 : 0 < p := by linarith only [hp]
  have ht0 : 0 < tau := by linarith only [ht.1]
  have ht2 : tau < 2 := by linarith only [ht.2]
  have hu : 0 < cy.u := Real.rpow_pos_of_pos (by change 0 < 2+tau^p; positivity) _
  have hd : 0 ≤ cy.d := by change 0 ≤ tau*cy.u; positivity
  have hdu : cy.d ≤ cy.u := by
    change tau*cy.u ≤ cy.u
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2.le hu.le
  have hr := cyclicReference_norms hp ht
  have hn : 0 < cy.nStar := by
    change 0 < (normalizedModel p tau 0).nStar
    rw [normalized_reference_input_length hp ht]
    exact hr.2.1
  have hrow (i : Fin 3) : cy.nStar*cy.d ≤
      ∑ m, _root_.HlawkaSchatten.powerGradient p (X.inputs i m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i))*cyclicReference p tau i m := by
    let U := fun m => X.inputs i m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i)
    have hUp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p U = 1 := alignment_normalized_unit hp0 _ (X.input_pos i)
    have hUd : U i ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hdiag i) (X.input_pos i).le
    have hUo (m : Fin 3) (hm : m ≠ i) : 0 ≤ U m :=
      div_nonneg (hother i m hm) (X.input_pos i).le
    have hh := mul_le_mul_of_nonneg_left
      (unit_signed_support_lower hp hd hdu U hUp i hUd hUo) hn.le
    rw [← normalized_reference_rows (p := p) (mu := 0) ht0 ht2 i]
    simpa only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, U, cy, mul_assoc, mul_left_comm, mul_comm] using hh
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  have htY : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal (cyclicReference p tau)) := by
    rw [hr.2.2.2.2.1]
    norm_num
  have htX : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X.inputs) := by rw [X.total_one]; norm_num
  have htotal := normSupportDefect_nonneg hp (stationarityTotal (cyclicReference p tau))
    (stationarityTotal X.inputs) htY htX
  rw [normSupportDefect, hr.2.2.2.2.1, X.total_one] at htotal
  simp only [div_one] at htotal
  change 3*cy.nStar*cy.d-1 ≤ comparisonAlignment p X (cyclicReference p tau)
  unfold comparisonAlignment
  simp only [Fin.sum_univ_three] at hsum htotal ⊢
  linarith only [hsum, htotal]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
