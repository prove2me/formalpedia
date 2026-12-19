-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.peak_head_mass
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T05:08:35.084279+00:00
-- url     : https://prove2.me/submissions/51b396a4-070b-4157-a1d0-254bc45e1d76

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_d5.hex_af.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_PeakDiscountClosedDomain
import Definitions.hex_64.hex_9b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_PeakDiscountDifferentiation
import Definitions.hex_21.hex_e6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakContract
import Definitions.hex_35.hex_f6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakPayloads
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_06.hex_c5.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainPeakActualDomain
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
import Theorems.hex_db.hex_47.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_MainPeakDomain_exists_original_hull
import Theorems.hex_43.hex_8c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_exists_reindexed
import Theorems.hex_2b.hex_32.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_main_peak_actual_domain
import Theorems.hex_05.hex_c6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_not_peak_cell_payload
import Theorems.hex_04.hex_e0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_discount_actual_beta_eq
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainPeak
/-- Put one chosen row last and sort ONLY the other two own norms by simultaneous permutation. -/
private theorem exists_peak_ordered_permutation (n : Fin 3 → ℝ) (i : Fin 3) :
    ∃ e : Equiv.Perm (Fin 3),e 2=i ∧ n (e 1) ≤ n (e 0) := by
  let e0 : Equiv.Perm (Fin 3) := Equiv.swap 2 i
  have he0 : e0 2=i := Equiv.swap_apply_left 2 i
  by_cases h : n (e0 1) ≤ n (e0 0)
  · exact ⟨e0,he0,h⟩
  · let e : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans e0
    refine ⟨e,?_,?_⟩
    · simpa only [e,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide : (2:Fin 3)≠0)
        (by decide : (2:Fin 3)≠1)] using he0
    · simpa only [e,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] using (lt_of_not_ge h).le
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainPeak
/-- The complete original closed hulls exclude a failed last head with no order imposed on its own length. -/
private theorem SharpTriple.ordered_peak_head_mass {p : ℝ} (hp : criticalExponent < p) (hp4 : p ≤ 17/4)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (horder : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 0)) :
    peakDiscountBeta peakDiscountC (1/(p-1)) < Y.pairUnit 2 2^p := by
  by_contra hn
  have hd := Y.main_peak_actual_domain hp hp4 hw hD horder
  obtain ⟨c,w,hw0,hs,hnorm⟩ := hd.exists_original_hull
  exact Y.not_peak_cell_payload hp hp4 hw hD (peakCellPayloads c) w hw0 hs hnorm (le_of_not_gt hn)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainPeak
/-- All actual diagonal heads satisfy the same strict mass cap after a true simultaneous permutation. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p) (hp4 : p ≤ 17/4)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (i : Fin 3) : 1-(17/25:ℝ)^p < Y.pairUnit i i^p := by
  obtain ⟨e,he,ho⟩ := exists_peak_ordered_permutation (fun j => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j)) i
  obtain ⟨Z,hinputs,hn,hpairs,hheads,htotal,hZD,hZT⟩ := Y.exists_reindexed e
  have hwZ (j : Fin 3) : 0<stationarityTotal Z.inputs j := by rw [htotal];exact hw (e j)
  have hDZ (j : Fin 3) : Z.IsDColumn j j := (hZD j j).2 (hD (e j))
  have horder : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Z.inputs 1) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Z.inputs 0) := by rw [hn,hn];exact ho
  have h := Z.ordered_peak_head_mass hp hp4 hwZ hDZ horder
  rwa [peak_discount_actual_beta_eq,hheads,he] at h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
