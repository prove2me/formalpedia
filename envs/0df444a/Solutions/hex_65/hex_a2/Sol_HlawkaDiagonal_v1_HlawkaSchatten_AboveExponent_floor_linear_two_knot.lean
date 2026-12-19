-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.floor_linear_two_knot
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:43:48.981633+00:00
-- url     : https://prove2.me/submissions/a4c99694-1515-4279-93f5-cadf8e820ace

import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_32.hex_25.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_TwoKnotColumnPayment
import Definitions.hex_b2.hex_0d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_WeightedDddFields
import Definitions.hex_24.hex_cb.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorDecomposition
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
import Theorems.hex_f0.hex_e4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_ddd_floor_column_reindex
import Theorems.hex_14.hex_93.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_column_fee_payment
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten Geometry
/-- The original varying-g fee pays all actual pair columns AFTER length reconstruction. -/
theorem _root_.solution {a b g0 g1 t0 t1 fee0 fee1 : ℝ}
    (n xyz pairs : Fin 3 → ℝ) (y : Fin 3 → Fin 4 → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hg0 : 0<g0) (hg1 : 0<g1) (hg : g0 ≤ g1)
    (hx : ∀ i,0 ≤ xyz i) (hcap0 : ∀ i,g0*xyz i ≤ 1) (hcap1 : ∀ i,g1*xyz i ≤ 1)
    (hn : ∀ i,0 ≤ n i) (hy : ∀ i j,0 ≤ y i j) (hy1 : ∀ (i : Fin 3) (j : Fin 3),y i j.succ ≤ 1)
    (ht0 : 0<t0) (ht : t0 ≤ t1)
    (hp0 : ∀ i,y i 0^(a*t0+b*t1)+n i*y i i.succ^(a*t0+b*t1)=pairs i)
    (hp1 : ∀ i,n (projectionNext i)*y i (projectionNext i).succ^(a*t0+b*t1)+
      n (projectionPrev i)*y i (projectionPrev i).succ^(a*t0+b*t1)=pairs i)
    (hPN : ∀ i,pairs i ≤ n (projectionNext i)+n (projectionPrev i))
    (hf0 : (g0-g1)^2/(8*min g0 g1) ≤ fee0)
    (hf1 : (g0-g1)^2/(8*min g0 g1) ≤ fee1) :
    (∑ i,pairs i) ≤ a*(dddFloorLinear n xyz g0 t0 y+fee0*dddFeeShape n xyz)+
      b*(dddFloorLinear n xyz g1 t1 y+fee1*dddFeeShape n xyz) := by
  let K := (g0-g1)^2/(8*min g0 g1)
  have hc (i : Fin 3) := two_knot_column_fee_payment (dddFloorColumnArgs y i)
    ha hb hab hg0 hg1 hg (hx i) (hcap0 i) (hcap1 i) (hn i)
    (hn (projectionNext i)) (hn (projectionPrev i))
    (by intro j;fin_cases j <;> simpa [dddFloorColumnArgs] using hy i _)
    (by simpa [dddFloorColumnArgs] using hy1 i (projectionNext i))
    (by simpa [dddFloorColumnArgs] using hy1 i (projectionPrev i)) ht0 ht
    (by simpa [dddFloorColumnArgs] using hp0 i)
    (by simpa [dddFloorColumnArgs] using hp1 i) (hPN i)
  have hshape : dddFeeShape n xyz=∑ i,xyz i*(n (projectionNext i)+n (projectionPrev i)) := by
    simp [dddFeeShape,Fin.sum_univ_three,projectionNext,projectionPrev]
    ring
  have hs0 : 0 ≤ dddFeeShape n xyz := by
    rw [hshape]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i)
      (add_nonneg (hn (projectionNext i)) (hn (projectionPrev i)))
  have hfees : K ≤ a*fee0+b*fee1 := by
    have h0 := mul_le_mul_of_nonneg_left hf0 ha
    have h1 := mul_le_mul_of_nonneg_left hf1 hb
    have hK : a*K+b*K=K := by rw [← add_mul,hab,one_mul]
    change a*K ≤ a*fee0 at h0
    change b*K ≤ b*fee1 at h1
    linarith only [h0,h1,hK]
  have hfee := mul_le_mul_of_nonneg_right hfees hs0
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hc i
  simp_rw [← ddd_floor_column_reindex] at hh
  have hid : (∑ i,(a*(∑ j : Fin 4,dddCoefficient n xyz g0 j i*y i j^t0)+
        b*(∑ j : Fin 4,dddCoefficient n xyz g1 j i*y i j^t1)+
        xyz i*K*(n (projectionNext i)+n (projectionPrev i))))=
      a*dddFloorLinear n xyz g0 t0 y+b*dddFloorLinear n xyz g1 t1 y+K*dddFeeShape n xyz := by
    rw [hshape]
    simp only [dddFloorLinear,Fin.sum_univ_three]
    ring
  change (∑ i,pairs i) ≤ ∑ i,_ at hh
  change (∑ i,pairs i) ≤ _
  change (∑ i,pairs i) ≤ ∑ i,(a*(∑ j : Fin 4,dddCoefficient n xyz g0 j i*y i j^t0)+
      b*(∑ j : Fin 4,dddCoefficient n xyz g1 j i*y i j^t1)+
      xyz i*K*(n (projectionNext i)+n (projectionPrev i))) at hh
  rw [hid] at hh
  nlinarith only [hh,hfee]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
