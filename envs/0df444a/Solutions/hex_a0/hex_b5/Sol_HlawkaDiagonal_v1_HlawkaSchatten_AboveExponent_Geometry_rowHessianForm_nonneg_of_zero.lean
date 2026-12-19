-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry.rowHessianForm_nonneg_of_zero
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:33:30.030732+00:00
-- url     : https://prove2.me/submissions/f5d284ef-b701-4f28-aaa6-2f506eaba7bd

import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_a6.hex_da.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_AllRow
import Definitions.hex_81.hex_86.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_RowHessian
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
import Theorems.hex_e7.hex_cb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_hasDerivAt_signedPowerSlope
import Theorems.hex_61.hex_a4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_hasDerivAt_rowForm_line
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology
private theorem scalarTotal_line (r h : Fin 3 → ℝ) (s : ℝ) :
    scalarTotal (r + s • h) = scalarTotal r + s * scalarTotal h := by
  simp only [scalarTotal, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology
private theorem scalarPair_line (r h : Fin 3 → ℝ) (s : ℝ) (i : Fin 3) :
    scalarPair (r + s • h) i = scalarPair r i + s * scalarPair h i := by
  simp only [scalarPair, scalarTotal_line, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology
private theorem hasDerivAt_gradient_power_line {p : ℝ} (hp : 2 < p)
    (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => _root_.HlawkaSchatten.powerGradient p (a + s * b) * b)
      ((p - 1) * |a + t * b| ^ (p - 2) * b ^ 2) t := by
  have hd := ((hasDerivAt_signedPowerSlope hp (a + t * b)).comp t
    (((hasDerivAt_id t).mul_const b).const_add a)).mul_const b
  simp only [_root_.HlawkaSchatten.powerGradient, id_eq, one_mul] at hd ⊢
  convert! hd using 1; ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology
private theorem hasDerivAt_rowSlope_line {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (X : Fin 3 → Fin n → ℝ) (r h : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => rowSlope p ell X (r + s • h) h)
      ((p - 1) * rowHessianForm p ell X (r + t • h) h) t := by
  have hi (i : Fin 3) := (hasDerivAt_gradient_power_line hp (r i) (h i) t).div_const
    (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i) ^ (p - 1))
  have ht := (hasDerivAt_gradient_power_line hp (scalarTotal r) (scalarTotal h) t).div_const
    (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X) ^ (p - 1))
  have hj (i : Fin 3) :=
    (hasDerivAt_gradient_power_line hp (scalarPair r i) (scalarPair h i) t).div_const
      (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i) ^ (p - 1))
  have hd := (((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)).const_mul
    (2 - ell)).add (ht.const_mul ell)).sub
      (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hj i))
  simp only [rowSlope, rowHessianForm, scalarTotal_line, scalarPair_line, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at hd ⊢
  convert! hd using 1; ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology
/-- The derivative of the actual derivative exists at every real line parameter. -/
private theorem hasDerivAt_deriv_rowForm_line {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (X : Fin 3 → Fin n → ℝ)
    (hx : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i))
    (hb : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i))
    (hw : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X)) (r h : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (deriv (fun s : ℝ => rowForm p ell X (r + s • h)))
      (p * (p - 1) * rowHessianForm p ell X (r + t • h) h) t := by
  have he : deriv (fun s : ℝ => rowForm p ell X (r + s • h)) =
      fun s => p * rowSlope p ell X (r + s • h) h :=
    funext fun s => (hasDerivAt_rowForm_line hp X hx hb hw r h s).deriv
  rw [he]
  convert! (hasDerivAt_rowSlope_line hp X r h t).const_mul p using 1; ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology
private theorem second_nonneg_of_localMin {f : ℝ → ℝ} {x d₁ d₂ : ℝ}
    (hmin : IsLocalMin f x) (h₁ : HasDerivAt f d₁ x)
    (h₂ : HasDerivAt (deriv f) d₂ x) : 0 ≤ d₂ := by
  by_contra hn
  have hnegative : deriv (deriv f) x < 0 := by
    rw [h₂.deriv]
    exact lt_of_not_ge hn
  have hzero : deriv f x = 0 := by
    rw [h₁.deriv]
    exact hmin.hasDerivAt_eq_zero h₁
  have hmax := isLocalMax_of_deriv_deriv_neg hnegative hzero h₁.continuousAt
  have heq : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hmin, hmax] with y hle hge
    exact le_antisymm hge hle
  have hsecond : deriv (deriv f) x = 0 := by
    have he := heq.deriv.deriv_eq
    simpa only [deriv_const', deriv_const] using he
  exact (ne_of_lt hnegative) hsecond
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology
/-- A zero of the globally nonnegative row form has a positive-semidefinite Hessian. -/
theorem _root_.solution {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (X : Fin 3 → Fin n → ℝ)
    (hx : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i))
    (hb : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i))
    (hw : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X)) (r₀ : Fin 3 → ℝ)
    (hrow : ∀ r : Fin 3 → ℝ, 0 ≤ rowForm p ell X r)
    (hzero : rowForm p ell X r₀ = 0) (h : Fin 3 → ℝ) :
    0 ≤ rowHessianForm p ell X r₀ h := by
  have hmin : IsLocalMin (fun s : ℝ => rowForm p ell X (r₀ + s • h)) 0 := by
    apply Filter.Eventually.of_forall
    intro s
    simpa only [zero_smul, add_zero, hzero] using hrow (r₀ + s • h)
  have h₁ := hasDerivAt_rowForm_line (ell := ell) hp X hx hb hw r₀ h 0
  have h₂ := hasDerivAt_deriv_rowForm_line (ell := ell) hp X hx hb hw r₀ h 0
  have hnonneg := second_nonneg_of_localMin hmin h₁ h₂
  simp only [zero_smul, add_zero] at hnonneg
  exact (mul_nonneg_iff_of_pos_left (mul_pos (by linarith) (by linarith))).mp hnonneg
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
