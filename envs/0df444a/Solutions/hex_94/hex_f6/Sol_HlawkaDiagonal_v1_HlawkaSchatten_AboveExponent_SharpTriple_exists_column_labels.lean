-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.exists_column_labels
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T01:00:50.194603+00:00
-- url     : https://prove2.me/submissions/eef6f0be-ab63-4af4-a646-e82dc5d05293

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
import Theorems.hex_61.hex_53.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_rowForm_vertex_cost_bound
import Theorems.hex_4f.hex_45.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_d_column_dominance
import Theorems.hex_e9.hex_d7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_pair_weight_bounds
import Theorems.hex_f1.hex_4f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_scalar_members_ne_zero
import Theorems.hex_0e.hex_a3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_stationarity
import Theorems.hex_cb.hex_4c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cost_bound_of_fin_three
import Theorems.hex_ae.hex_b4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_cost_fin_three
import Theorems.hex_e2.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_pos_and_lt_one
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
import Theorems.hex_f6.hex_bd.Thm_HlawkaDiagonal_v1_HlawkaSchatten_powerGradient_mul_of_pos
import Theorems.hex_92.hex_ff.Thm_HlawkaSchatten_powerGradient_eq_signedPower
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem next_next (i : Fin 3) : projectionNext (projectionNext i) = projectionPrev i := by
  fin_cases i <;> decide
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem prev_prev (i : Fin 3) : projectionPrev (projectionPrev i) = projectionNext i := by
  fin_cases i <;> decide
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem next_prev (i : Fin 3) : projectionNext (projectionPrev i) = i := by
  fin_cases i <;> decide
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem prev_next (i : Fin 3) : projectionPrev (projectionNext i) = i := by
  fin_cases i <;> decide
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem index_cases (i j : Fin 3) :
    j = i ∨ j = projectionNext i ∨ j = projectionPrev i := by
  fin_cases i <;> fin_cases j <;> decide
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem total_entries (X : Fin 3 → Fin 3 → ℝ) (i m : Fin 3) :
    stationarityTotal X m = X i m + X (projectionNext i) m + X (projectionPrev i) m := by
  fin_cases i <;>
    simp [stationarityTotal, Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem pair_entries (X : Fin 3 → Fin 3 → ℝ) (i m : Fin 3) :
    stationarityPair X i m = X (projectionNext i) m + X (projectionPrev i) m := by
  change stationarityTotal X m - X i m = _
  rw [total_entries X i m]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem gradient_pos_abs (p x : ℝ) (hx : 0 < x) :
    _root_.HlawkaSchatten.powerGradient p x = |x| ^ (p - 1) := by
  rw [_root_.HlawkaSchatten.powerGradient_eq_signedPower]
  simp only [_root_.HlawkaSchatten.signedPower, sign_pos hx, SignType.coe_one, one_mul]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem gradient_pos_rpow (p x : ℝ) (hx : 0 < x) :
    _root_.HlawkaSchatten.powerGradient p x = x ^ (p - 1) := by
  rw [gradient_pos_abs p x hx, abs_of_pos hx]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem gradient_div_pos (p x : ℝ) {c : ℝ} (hc : 0 < c) :
    _root_.HlawkaSchatten.powerGradient p (x / c) = (c ^ (p - 1))⁻¹ * _root_.HlawkaSchatten.powerGradient p x := by
  have hpow : 0 < c ^ (p - 1) := Real.rpow_pos_of_pos hc _
  have h := powerGradient_mul_of_pos p (x / c) hc
  rw [mul_div_cancel₀ _ hc.ne'] at h
  calc
    _root_.HlawkaSchatten.powerGradient p (x / c) = ((c ^ (p - 1))⁻¹ * c ^ (p - 1)) *
        _root_.HlawkaSchatten.powerGradient p (x / c) := by rw [inv_mul_cancel₀ hpow.ne', one_mul]
    _ = (c ^ (p - 1))⁻¹ * (c ^ (p - 1) * _root_.HlawkaSchatten.powerGradient p (x / c)) := by ring
    _ = (c ^ (p - 1))⁻¹ * _root_.HlawkaSchatten.powerGradient p x := by rw [← h]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem coefficient_stationarity {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) :
    (2 - sharpReciprocal p) / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) ^ (p - 1) *
        _root_.HlawkaSchatten.powerGradient p (Y.inputs i m) +
      sharpReciprocal p * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs m) =
        _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionNext i) m) +
          _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionPrev i) m) := by
  have h := Y.stationarity hp i m
  rw [gradient_div_pos p _ (Y.input_pos i)] at h
  change (2 - sharpReciprocal p) *
      ((_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) ^ (p - 1))⁻¹ * _root_.HlawkaSchatten.powerGradient p (Y.inputs i m)) =
    _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionNext i) m) +
      _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionPrev i) m) -
        sharpReciprocal p * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs m) at h
  simp only [div_eq_mul_inv]
  linear_combination h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem actual_vertex_bound {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i : Fin 3) :
    (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs (projectionNext i)) ^ (p - 1))⁻¹ +
        (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs (projectionPrev i)) ^ (p - 1))⁻¹ ≤
      (2 - sharpReciprocal p) / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) ^ (p - 1) + sharpReciprocal p := by
  have hp2 : 2 < p := two_lt_criticalExponent.trans hp
  have hp1 : 1 < p := by linarith
  have hl := sharpReciprocal_pos_and_lt_one hp
  have hcost (a b c : Fin 4 → ℝ) : pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c ≤
      (2 - sharpReciprocal p) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c +
        sharpReciprocal p * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (a + b + c) :=
    cost_bound_of_fin_three hp1 hl.1 hl.2 (sharpReciprocal_cost_fin_three hp1) a b c
  have hw : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal Y.inputs) := by rw [Y.total_one]; norm_num
  have h := rowForm_vertex_cost_bound hp2 hcost Y.inputs Y.cost_eq
    Y.input_pos Y.pair_pos hw i
  simpa only [Y.total_one, Real.one_rpow, div_one] using h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem weighted_power_strict {s A L B C t a b : ℝ} (hs : 1 < s)
    (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hB : 0 < B) (hC : 0 < C)
    (hBA : B ≤ A) (hCA : C ≤ A) (hBC : B + C ≤ A + L) :
    B * (t + a) ^ s + C * (t + b) ^ s < A * (t + a + b) ^ s + L * t ^ s := by
  have hd : 0 < a + b := add_pos ha hb
  have hab : a / (a + b) + b / (a + b) = 1 := by
    rw [← add_div, div_self hd.ne']
  have hba : b / (a + b) + a / (a + b) = 1 := by simpa only [add_comm] using hab
  have hne : t ≠ t + a + b := ne_of_lt (by linarith)
  have hT : 0 ≤ t + a + b := by positivity
  have h1 := (strictConvexOn_rpow hs).2 ht.le hT hne (div_pos hb hd) (div_pos ha hd) hba
  have h2 := (strictConvexOn_rpow hs).2 ht.le hT hne (div_pos ha hd) (div_pos hb hd) hab
  have he1 : b / (a + b) * t + a / (a + b) * (t + a + b) = t + a := by
    field_simp [hd.ne']
    ring
  have he2 : a / (a + b) * t + b / (a + b) * (t + a + b) = t + b := by
    field_simp [hd.ne']
    ring
  simp only [smul_eq_mul, he1] at h1
  simp only [smul_eq_mul, he2] at h2
  have hsum := add_lt_add (mul_lt_mul_of_pos_left h1 hB) (mul_lt_mul_of_pos_left h2 hC)
  let U := (a * B + b * C) / (a + b)
  have hU : U ≤ A := by
    apply (div_le_iff₀ hd).mpr
    calc
      a * B + b * C ≤ a * A + b * A :=
        add_le_add (mul_le_mul_of_nonneg_left hBA ha.le) (mul_le_mul_of_nonneg_left hCA hb.le)
      _ = A * (a + b) := by ring
  have hid : B * (b / (a + b) * t ^ s + a / (a + b) * (t + a + b) ^ s) +
      C * (a / (a + b) * t ^ s + b / (a + b) * (t + a + b) ^ s) =
        U * ((t + a + b) ^ s - t ^ s) + (B + C) * t ^ s := by
    dsimp only [U]
    field_simp [hd.ne']
    ring
  rw [hid] at hsum
  have hdiff : 0 ≤ (t + a + b) ^ s - t ^ s := sub_nonneg.mpr
    (Real.rpow_le_rpow ht.le (by linarith) (by linarith))
  have hbound := add_le_add (mul_le_mul_of_nonneg_right hU hdiff)
    (mul_le_mul_of_nonneg_right hBC (Real.rpow_nonneg ht.le s))
  calc
    _ < U * ((t + a + b) ^ s - t ^ s) + (B + C) * t ^ s := hsum
    _ ≤ A * ((t + a + b) ^ s - t ^ s) + (A + L) * t ^ s := hbound
    _ = _ := by ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem no_two_complements {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (m k : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hn : Y.inputs (projectionNext k) m < 0)
    (hpv : Y.inputs (projectionPrev k) m < 0) : False := by
  have hp2 : 2 < p := two_lt_criticalExponent.trans hp
  let t := stationarityTotal Y.inputs m
  let a := -Y.inputs (projectionNext k) m
  let b := -Y.inputs (projectionPrev k) m
  let A := (2 - sharpReciprocal p) / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs k) ^ (p - 1)
  let B := (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs (projectionNext k)) ^ (p - 1))⁻¹
  let C := (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs (projectionPrev k)) ^ (p - 1))⁻¹
  have ht : 0 < t := hw
  have ha : 0 < a := neg_pos.mpr hn
  have hb : 0 < b := neg_pos.mpr hpv
  have hB : 0 < B := inv_pos.mpr (Real.rpow_pos_of_pos (Y.pair_pos _) _)
  have hC : 0 < C := inv_pos.mpr (Real.rpow_pos_of_pos (Y.pair_pos _) _)
  have hBA : B ≤ A := (Y.pair_weight_bounds hp k).1
  have hCA : C ≤ A := (Y.pair_weight_bounds hp k).2
  have hBC : B + C ≤ A + sharpReciprocal p := actual_vertex_bound hp Y k
  have hr : Y.inputs k m = t + a + b := by
    have h := total_entries Y.inputs k m
    dsimp only [t, a, b]
    linarith only [h]
  have hPN : stationarityPair Y.inputs (projectionNext k) m = t + a := by
    change stationarityTotal Y.inputs m - Y.inputs (projectionNext k) m = _
    dsimp only [t, a]
    ring
  have hPP : stationarityPair Y.inputs (projectionPrev k) m = t + b := by
    change stationarityTotal Y.inputs m - Y.inputs (projectionPrev k) m = _
    dsimp only [t, b]
    ring
  have hstat := coefficient_stationarity hp Y k m
  unfold SharpTriple.pairUnit at hstat
  rw [gradient_div_pos p _ (Y.pair_pos (projectionNext k)),
    gradient_div_pos p _ (Y.pair_pos (projectionPrev k))] at hstat
  change A * _root_.HlawkaSchatten.powerGradient p (Y.inputs k m) + sharpReciprocal p * _root_.HlawkaSchatten.powerGradient p t =
    B * _root_.HlawkaSchatten.powerGradient p (stationarityPair Y.inputs (projectionNext k) m) +
      C * _root_.HlawkaSchatten.powerGradient p (stationarityPair Y.inputs (projectionPrev k) m) at hstat
  rw [hr, hPN, hPP, gradient_pos_rpow p (t + a + b) (by positivity),
    gradient_pos_rpow p t ht, gradient_pos_rpow p (t + a) (by positivity),
    gradient_pos_rpow p (t + b) (by positivity)] at hstat
  have hstrict := weighted_power_strict (s := p - 1) (A := A) (L := sharpReciprocal p)
    (by linarith) ht ha hb hB hC hBA hCA hBC
  linarith only [hstat, hstrict]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- A positive actual total cannot have two distinct negative input entries. -/
private theorem SharpTriple.not_two_negative_entries {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (i j : Fin 3) (hij : i ≠ j) :
    ¬ (Y.inputs i m < 0 ∧ Y.inputs j m < 0) := by
  rintro ⟨hi, hj⟩
  rcases index_cases i j with hji | hjn | hjp
  · exact hij hji.symm
  · subst j
    apply no_two_complements hp Y m (projectionPrev i) hw
    · simpa only [next_prev] using hi
    · simpa only [prev_prev] using hj
  · subst j
    apply no_two_complements hp Y m (projectionNext i) hw
    · simpa only [next_next] using hj
    · simpa only [prev_next] using hi
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- Nonzero actual inputs leave a single-negative or an all-positive maximal-pair case. -/
private theorem SharpTriple.column_has_label {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m) :
    ∃ i : Fin 3, Y.HasColumnLabel i m := by
  classical
  have hn := (Y.scalar_members_ne_zero hp).1
  by_cases hneg : ∃ i : Fin 3, Y.inputs i m < 0
  · obtain ⟨i, hi⟩ := hneg
    refine ⟨i, Or.inl ⟨hi, ?_⟩⟩
    intro j hji
    rcases lt_or_gt_of_ne (hn j m) with hj | hj
    · exact (Y.not_two_negative_entries hp m hw i j hji.symm ⟨hi, hj⟩).elim
    · exact hj
  · have hpos (j : Fin 3) : 0 < Y.inputs j m := by
      rcases lt_or_gt_of_ne (hn j m) with hj | hj
      · exact (hneg ⟨j, hj⟩).elim
      · exact hj
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun j : Fin 3 => Y.pairUnit j m)
      Finset.univ_nonempty
    exact ⟨i, Or.inr ⟨hpos, fun j => hi j (Finset.mem_univ j)⟩⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- Labels can be selected with maximal absolute pair heads, without claiming a bijection. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ m : Fin 3, 0 < stationarityTotal Y.inputs m) :
    ∃ label : Fin 3 → Fin 3, ∀ m : Fin 3,
      Y.HasColumnLabel (label m) m ∧
        0 < Y.pairUnit (label m) m ∧
        ∀ j : Fin 3, |Y.pairUnit j m| ≤ Y.pairUnit (label m) m := by
  classical
  have hchoose (m : Fin 3) : ∃ i : Fin 3, Y.HasColumnLabel i m ∧ 0 < Y.pairUnit i m ∧
      ∀ j : Fin 3, |Y.pairUnit j m| ≤ Y.pairUnit i m := by
    obtain ⟨i, hi⟩ := Y.column_has_label hp m (hw m)
    rcases hi with hD | hT
    · have h := Y.d_column_dominance hp i m (hw m) hD
      refine ⟨i, Or.inl hD, h.1, ?_⟩
      intro j
      by_cases hji : j = i
      · subst j
        exact (abs_of_pos h.1).le
      · exact (h.2.2.2 j hji).le
    · have hpair (j : Fin 3) : 0 < Y.pairUnit j m := by
        unfold SharpTriple.pairUnit
        apply div_pos _ (Y.pair_pos j)
        rw [pair_entries]
        exact add_pos (hT.1 _) (hT.1 _)
      refine ⟨i, Or.inr hT, hpair i, ?_⟩
      intro j
      rw [abs_of_pos (hpair j)]
      exact hT.2 j
  let label (m : Fin 3) := Classical.choose (hchoose m)
  exact ⟨label, fun m => Classical.choose_spec (hchoose m)⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
