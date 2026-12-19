-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.exists_aligned_column_labels
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T02:32:54.268839+00:00
-- url     : https://prove2.me/submissions/499b9cce-cb60-4d89-816b-aeda968d8546

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_43.hex_1e.Def_HlawkaDiagonal_v1_Data_FinalSupport_DiagonalConstruction_Coordinates
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
import Theorems.hex_78.hex_81.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_column_labels_bijective_and_t_head
import Theorems.hex_94.hex_f6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_exists_column_labels
import Theorems.hex_2a.hex_43.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_exists_oriented
import Theorems.hex_b7.hex_4b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_exists_positive_total_orientation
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
/-- Positive total orientation and the derived label bijection align the actual columns. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (X : SharpTriple p) :
    ∃ (e : Equiv.Perm (Fin 3)) (sgn : Fin 3 → ℝ) (Y : SharpTriple p),
      (∀ m, sgn m = 1 ∨ sgn m = -1) ∧
      (∀ i m, Y.inputs i m = sgn m * X.inputs i (e m)) ∧
      (∀ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i)) ∧
      (∀ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs i) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs i)) ∧
      (∀ m, stationarityTotal Y.inputs m = sgn m * stationarityTotal X.inputs (e m)) ∧
      (∀ m, 0 < stationarityTotal Y.inputs m) ∧
      (∀ m, Y.HasColumnLabel m m) ∧
      ∀ m, Y.IsTColumn m m → stationarityTotal Y.inputs m < Y.pairUnit m m := by
  classical
  obtain ⟨s, Z, hs, hZi, hZn, hZb, hZt, hZw⟩ := X.exists_positive_total_orientation hp
  obtain ⟨label, hlabel⟩ := Z.exists_column_labels hp hZw
  have hvalid (m : Fin 3) : Z.HasColumnLabel (label m) m := (hlabel m).1
  have hbij := (Z.column_labels_bijective_and_t_head hp hZw label hvalid).1
  let e0 : Equiv.Perm (Fin 3) := Equiv.ofBijective label hbij
  let e : Equiv.Perm (Fin 3) := e0.symm
  have he (m : Fin 3) : label (e m) = m := e0.apply_symm_apply m
  obtain ⟨Y, hYi, hYn, hYb, hYt⟩ :=
    Z.exists_oriented e (fun _ => 1) (fun _ => by norm_num)
  have hinput (i m : Fin 3) : Y.inputs i m = Z.inputs i (e m) := by
    rw [hYi i]
    exact one_mul _
  have htotal (m : Fin 3) : stationarityTotal Y.inputs m =
      stationarityTotal Z.inputs (e m) := by
    rw [hYt]
    exact one_mul _
  have hpair (i m : Fin 3) : Y.pairUnit i m = Z.pairUnit i (e m) := by
    unfold SharpTriple.pairUnit
    rw [hYb i]
    change (stationarityTotal Y.inputs m - Y.inputs i m) /
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Z.inputs i) =
      (stationarityTotal Z.inputs (e m) - Z.inputs i (e m)) /
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Z.inputs i)
    rw [htotal m, hinput i m]
  have hrel (i m : Fin 3) : Y.HasColumnLabel i m ↔ Z.HasColumnLabel i (e m) := by
    simp only [SharpTriple.HasColumnLabel, SharpTriple.IsDColumn, SharpTriple.IsTColumn,
      hinput, hpair]
  have hw (m : Fin 3) : 0 < stationarityTotal Y.inputs m := by
    rw [htotal m]
    exact hZw (e m)
  have haligned (m : Fin 3) : Y.HasColumnLabel m m := by
    apply (hrel m m).mpr
    have h := hvalid (e m)
    rw [he m] at h
    exact h
  refine ⟨e, (fun m => s (e m)), Y, (fun m => hs (e m)), ?_, ?_, ?_, ?_, hw, haligned, ?_⟩
  · intro i m
    rw [hinput i m, hZi i (e m)]
  · intro i
    exact (hYn i).trans (hZn i)
  · intro i
    exact (hYb i).trans (hZb i)
  · intro m
    rw [htotal m, hZt (e m)]
  · exact (Y.column_labels_bijective_and_t_head hp hw (fun m => m) haligned).2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
