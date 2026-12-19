-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.one_t_cross_power_deficit
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:21:36.099604+00:00
-- url     : https://prove2.me/submissions/8786d561-ed3d-4461-83c1-e1019d65921c

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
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
import Theorems.hex_4f.hex_45.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_d_column_dominance
import Theorems.hex_0e.hex_a3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_stationarity
import Theorems.hex_e2.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_pos_and_lt_one
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
import Theorems.hex_99.hex_f6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_rpow
import Theorems.hex_fc.hex_12.Thm_HlawkaDiagonal_v1_HlawkaSchatten_powerGradient_zero
import Theorems.hex_94.hex_d0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_strictConvexOn_abs_rpow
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
private theorem gradient_pos (p x : ℝ) (hx : 0 < x) : _root_.HlawkaSchatten.powerGradient p x = x ^ (p - 1) := by
  rw [_root_.HlawkaSchatten.powerGradient_eq_signedPower]
  simp only [_root_.HlawkaSchatten.signedPower, sign_pos hx, SignType.coe_one, one_mul, abs_of_pos hx]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem gradient_pos_abs (p x : ℝ) (hx : 0 < x) :
    _root_.HlawkaSchatten.powerGradient p x = |x| ^ (p - 1) := by rw [gradient_pos p x hx, abs_of_pos hx]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem gradient_neg_abs (p x : ℝ) (hx : x < 0) :
    _root_.HlawkaSchatten.powerGradient p x = -|x| ^ (p - 1) := by
  rw [_root_.HlawkaSchatten.powerGradient_eq_signedPower]
  simp only [_root_.HlawkaSchatten.signedPower, sign_neg hx, SignType.coe_neg, SignType.coe_one, neg_mul, one_mul]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem strict_pair_spread {q a b u v : ℝ} (hq : 1 < q)
    (hsum : a + b = u + v) (ha : a < u) (hb : b < u) :
    |a| ^ q + |b| ^ q < |u| ^ q + |v| ^ q := by
  have hva : v < a := by linarith
  have hvu : v < u := hva.trans ha
  have hd : 0 < u - v := sub_pos.mpr hvu
  let θ := (a - v) / (u - v)
  let η := (u - a) / (u - v)
  have hθ : 0 < θ := div_pos (sub_pos.mpr hva) hd
  have hη : 0 < η := div_pos (sub_pos.mpr ha) hd
  have hsumθη : θ + η = 1 := by
    dsimp only [θ, η]
    field_simp [hd.ne']
    ring
  have hsumηθ : η + θ = 1 := by linarith
  have ha' : η * v + θ * u = a := by
    dsimp only [θ, η]
    field_simp [hd.ne']
    ring
  have hb' : θ * v + η * u = b := by
    have hbe : b = u + v - a := by linarith
    rw [hbe]
    dsimp only [θ, η]
    field_simp [hd.ne']
    ring
  have hca := (strictConvexOn_abs_rpow hq).2 (Set.mem_univ v) (Set.mem_univ u)
    (ne_of_lt hvu) hη hθ hsumηθ
  have hcb := (strictConvexOn_abs_rpow hq).2 (Set.mem_univ v) (Set.mem_univ u)
    (ne_of_lt hvu) hθ hη hsumθη
  simp only [smul_eq_mul, ha', hb'] at hca hcb
  have he : (η * |v| ^ q + θ * |u| ^ q) +
      (θ * |v| ^ q + η * |u| ^ q) = |u| ^ q + |v| ^ q := by
    calc
      _ = (θ + η) * (|u| ^ q + |v| ^ q) := by ring
      _ = _ := by rw [hsumθη, one_mul]
  exact he ▸ add_lt_add hca hcb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem abs_gradient {p : ℝ} (hp : 1 < p) (x : ℝ) :
    |_root_.HlawkaSchatten.powerGradient p x| = |x| ^ (p - 1) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [gradient_neg_abs p x hx, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  · subst x
    simp only [powerGradient_zero, abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne']
  · rw [gradient_pos_abs p x hx, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem conjugate_product {p : ℝ} (hp : 1 < p) :
    (p - 1) * (p / (p - 1)) = p := by
  field_simp [(sub_pos.mpr hp).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem gradient_dual_power {p : ℝ} (hp : 1 < p) (x : ℝ) :
    |_root_.HlawkaSchatten.powerGradient p x| ^ (p / (p - 1)) = |x| ^ p := by
  rw [abs_gradient hp, ← Real.rpow_mul (abs_nonneg x), conjugate_product hp]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem charged_gradient_dual_power {p A : ℝ} (hp : 1 < p) (hA : 0 ≤ A) (x : ℝ) :
    |A * _root_.HlawkaSchatten.powerGradient p x| ^ (p / (p - 1)) = A ^ (p / (p - 1)) * |x| ^ p := by
  rw [abs_mul, abs_of_nonneg hA, Real.mul_rpow hA (abs_nonneg _), gradient_dual_power hp]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem normalized_power_sum {p : ℝ} (hp : 0 < p) (v : Fin 3 → ℝ)
    (hv : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) : ∑ m : Fin 3, |v m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v| ^ p = 1 := by
  simp only [abs_div, abs_of_pos hv, Real.div_rpow (abs_nonneg _) hv.le]
  rw [← Finset.sum_div]
  have hs : (∑ m : Fin 3, |v m| ^ p) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ p := by
    simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp v).symm
  rw [hs, div_self (Real.rpow_pos_of_pos hv p).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem input_power_sum {p : ℝ} (hp : 0 < p) (Y : SharpTriple p) (i : Fin 3) :
    ∑ m : Fin 3, |Y.inputUnit i m| ^ p = 1 := normalized_power_sum hp _ (Y.input_pos i)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem pair_power_sum {p : ℝ} (hp : 0 < p) (Y : SharpTriple p) (i : Fin 3) :
    ∑ m : Fin 3, |Y.pairUnit i m| ^ p = 1 := normalized_power_sum hp _ (Y.pair_pos i)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem total_power_sum {p : ℝ} (hp : 0 < p) (Y : SharpTriple p) :
    ∑ m : Fin 3, |stationarityTotal Y.inputs m| ^ p = 1 := by
  have h := lpNorm_rpow hp (stationarityTotal Y.inputs)
  rw [Y.total_one, Real.one_rpow] at h
  simpa only [Real.norm_eq_abs] using h.symm
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The actual two negative columns force a strict reversed power comparison on the positive column. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (k : Fin 3)
    (hw : ∀ m : Fin 3, 0 < stationarityTotal Y.inputs m)
    (hT : Y.IsTColumn k k) (hD : ∀ m : Fin 3, m ≠ k → Y.IsDColumn m m) :
    |Y.pairUnit (projectionNext k) k| ^ p + |Y.pairUnit (projectionPrev k) k| ^ p <
      sharpReciprocal p ^ (p / (p - 1)) * |stationarityTotal Y.inputs k| ^ p +
        (2 - sharpReciprocal p) ^ (p / (p - 1)) * |Y.inputUnit k k| ^ p := by
  classical
  have hp2 : 2 < p := two_lt_criticalExponent.trans hp
  have hp1 : 1 < p := by linarith only [hp2]
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let l := sharpReciprocal p
  let A := 2 - l
  let q := p / (p - 1)
  let F : Fin 3 → Fin 3 → ℝ := fun j m => _root_.HlawkaSchatten.powerGradient p (Y.pairUnit j m)
  let Q0 : Fin 3 → ℝ := fun m => l * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs m)
  let Qk : Fin 3 → ℝ := fun m => A * _root_.HlawkaSchatten.powerGradient p (Y.inputUnit k m)
  let d : Fin 3 → ℝ := fun m =>
    |Y.pairUnit (projectionNext k) m| ^ p + |Y.pairUnit (projectionPrev k) m| ^ p -
      l ^ q * |stationarityTotal Y.inputs m| ^ p - A ^ q * |Y.inputUnit k m| ^ p
  have hl0 : 0 < l := (sharpReciprocal_pos_and_lt_one hp).1
  have hl1 : l < 1 := (sharpReciprocal_pos_and_lt_one hp).2
  have hA : 0 < A := by dsimp only [A]; linarith only [hl1]
  have hA1 : 1 < A := by dsimp only [A]; linarith only [hl1]
  have hq : 1 < q := (lt_div_iff₀ (sub_pos.mpr hp1)).mpr (by linarith)
  have hsta (m : Fin 3) : Q0 m + Qk m = F (projectionNext k) m + F (projectionPrev k) m := by
    have h := Y.stationarity hp k m
    change A * _root_.HlawkaSchatten.powerGradient p (Y.inputUnit k m) =
      F (projectionNext k) m + F (projectionPrev k) m - Q0 m at h
    dsimp only [Qk]
    linarith only [h]
  have hpositive (m : Fin 3) (hm : m ≠ k) : 0 < d m := by
    have hDm := hD m hm
    have hdom := Y.d_column_dominance hp m m (hw m) hDm
    have huk : 0 < Y.inputUnit k m := div_pos (hDm.2 k (Ne.symm hm)) (Y.input_pos k)
    have hQ0 : Q0 m < F m m := by
      dsimp only [Q0, F, l]
      rw [gradient_pos p _ (hw m), gradient_pos p _ hdom.1]
      exact hdom.2.1
    have hQk : Qk m < F m m := by
      dsimp only [Qk, F, A, l]
      rw [gradient_pos p _ huk, gradient_pos p _ hdom.1]
      simpa only [abs_of_pos huk] using hdom.2.2.1 k
    have hidx : m = projectionNext k ∨ m = projectionPrev k := by
      fin_cases k <;> fin_cases m <;> simp_all [projectionNext, projectionPrev]
    have hspread : |Q0 m| ^ q + |Qk m| ^ q <
        |F (projectionNext k) m| ^ q + |F (projectionPrev k) m| ^ q := by
      rcases hidx with rfl | rfl
      · exact strict_pair_spread hq (hsta (projectionNext k)) hQ0 hQk
      · have heq : Q0 (projectionPrev k) + Qk (projectionPrev k) =
            F (projectionPrev k) (projectionPrev k) + F (projectionNext k) (projectionPrev k) := by
          rw [add_comm (F (projectionPrev k) (projectionPrev k))]
          exact hsta (projectionPrev k)
        simpa only [add_comm] using strict_pair_spread hq heq hQ0 hQk
    dsimp only [Q0, Qk, F, q] at hspread
    rw [charged_gradient_dual_power hp1 hl0.le, charged_gradient_dual_power hp1 hA.le,
      gradient_dual_power hp1, gradient_dual_power hp1] at hspread
    dsimp only [d, q]
    linarith only [hspread]
  have hconst : 2 < l ^ q + A ^ q := by
    have hs : (1 : ℝ) + 1 = A + l := by dsimp only [A]; ring
    have h := strict_pair_spread hq hs hA1 hA1
    norm_num only [abs_one, Real.one_rpow, abs_of_pos hA, abs_of_pos hl0] at h
    linarith only [h]
  have hsum : (∑ m, d m) = 2 - l ^ q - A ^ q := by
    simp only [d, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      pair_power_sum hp0 Y, input_power_sum hp0 Y, total_power_sum hp0 Y, mul_one]
    ring
  have hnonneg : 0 ≤ ∑ m ∈ Finset.univ.erase k, d m :=
    Finset.sum_nonneg fun m hm => (hpositive m (Finset.ne_of_mem_erase hm)).le
  have herase : (∑ m ∈ Finset.univ.erase k, d m) + d k = ∑ m, d m :=
    Finset.sum_erase_add _ _ (Finset.mem_univ k)
  have hlast : d k < 0 := by linarith only [hnonneg, herase, hsum, hconst]
  dsimp only [d, l, A, q] at hlast
  linarith only [hlast]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
